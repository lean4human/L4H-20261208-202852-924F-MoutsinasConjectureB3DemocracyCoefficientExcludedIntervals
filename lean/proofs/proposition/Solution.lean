import Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Matrix Finset

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {g r : Fin n → ℝ}

private def ResidualBalance (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) : Prop :=
  ∀ i, moutsinasIndegree A i * r i = ∑ j, A i j * r j

private theorem arc_nonneg (ha : MoutsinasIsUnweightedDigraph A) (i j : Fin n) :
    0 ≤ A i j := by
  rcases ha.1 i j with h | h <;> simp [h]

private theorem quad (s q : ℝ) (hq : 0 ≤ q)
    (h : ∀ t : ℝ, 0 ≤ t * t * q - 2 * t * s) : s = 0 := by
  let t := s / (q + 1)
  have ht : t * (q + 1) = s := div_mul_cancel₀ _ (by linarith)
  by_contra hn
  have hn' : t ≠ 0 := by intro he; rw [he, zero_mul] at ht; exact hn ht.symm
  have e := h t
  rw [← ht] at e
  nlinarith only [e, mul_pos (sq_pos_of_ne_zero hn') (show 0 < q + 2 by linarith)]

private theorem normal_eq (hg : MoutsinasIsForwardLevels A g)
    (hr : r = moutsinasIndegree A - (diagonal (moutsinasIndegree A) - A)ᵀ *ᵥ g) :
    ResidualBalance A r := by
  let d := moutsinasIndegree A
  let M := (diagonal d - A)ᵀ
  have sq (x : Fin n → ℝ) : moutsinasForwardResidual A x ^ 2 =
      (d - M *ᵥ x) ⬝ᵥ (d - M *ᵥ x) := by
    unfold moutsinasForwardResidual
    dsimp only
    rw [EuclideanSpace.real_norm_sq_eq]
    apply sum_congr rfl
    intro i _
    change ((M *ᵥ x) i - d i) ^ 2 = (d i - (M *ᵥ x) i) * (d i - (M *ᵥ x) i)
    ring
  have horth (v : Fin n → ℝ) : r ⬝ᵥ (M *ᵥ v) = 0 := by
    apply quad _ ((M *ᵥ v) ⬝ᵥ (M *ᵥ v))
    · exact sum_nonneg fun i _ => mul_self_nonneg _
    intro t
    have e := pow_le_pow_left₀ (show 0 ≤ moutsinasForwardResidual A g from norm_nonneg _)
      (hg.1 (g + t • v)) 2
    rw [sq, sq, mulVec_add, mulVec_smul, ← sub_sub, ← hr] at e
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (M *ᵥ v) r] at e
    linarith only [e]
  intro i
  have h := horth (Pi.single i 1)
  dsimp only [M] at h
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_single, mul_one, sub_mulVec,
    Pi.sub_apply, mulVec_diagonal, sub_eq_zero] at h
  exact h

private theorem pair_orth (hr : r = moutsinasIndegree A -
    (diagonal (moutsinasIndegree A) - A)ᵀ *ᵥ g)
    {u : Fin n → ℝ} (hu : ResidualBalance A u) :
    ∑ i, u i * (moutsinasIndegree A i - r i) = 0 := by
  have e : (diagonal (moutsinasIndegree A) - A) *ᵥ u = 0 := by
    ext i
    rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal, Pi.zero_apply, sub_eq_zero]
    exact hu i
  change u ⬝ᵥ (moutsinasIndegree A - r) = 0
  rw [hr, sub_sub_cancel, dotProduct_mulVec, vecMul_transpose, e, zero_dotProduct]

private theorem positive_residual (ha : MoutsinasIsUnweightedDigraph A)
    (hr : r = moutsinasIndegree A - (diagonal (moutsinasIndegree A) - A)ᵀ *ᵥ g)
    (hb : ResidualBalance A r) : ∀ i, 0 ≤ r i := by
  let d := moutsinasIndegree A
  let u := fun i => min (r i) 0
  have hd (i) : 0 ≤ d i := sum_nonneg fun j _ => arc_nonneg ha j i
  have hu : ResidualBalance A u := by
    have h (i) : 0 ≤ d i * u i - ∑ j, A i j * u j := by
      apply sub_nonneg.mpr
      by_cases hi : r i ≤ 0
      · rw [show u i = r i from min_eq_left hi, show d i * r i = _ from hb i]
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (arc_nonneg ha i j)
      · rw [show u i = 0 from min_eq_right (le_of_not_ge hi), mul_zero]
        exact sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (arc_nonneg ha i j) (min_le_right _ _)
    have e : (∑ i, (d i * u i - ∑ j, A i j * u j)) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero, sum_comm (f := fun i j => A i j * u j)]
      exact sum_congr rfl fun i _ => sum_mul ..
    intro i
    exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp e i (mem_univ i))
  have h (i) : u i * (moutsinasIndegree A i - r i) ≤ 0 := by
    by_cases hi : r i ≤ 0
    · exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (sub_nonneg.mpr (hi.trans (hd i)))
    · rw [show u i = 0 from min_eq_right (le_of_not_ge hi), zero_mul]
  intro i
  have hi := (sum_eq_zero_iff_of_nonpos (fun j _ => h j)).mp (pair_orth hr hu) i (mem_univ i)
  by_contra! hn
  exact (mul_neg_of_neg_of_pos (show u i < 0 from lt_of_le_of_lt (min_le_left _ _) hn)
    (sub_pos.mpr (hn.trans_le (hd i)))).ne hi


private theorem two_le {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i)
    {i j : Fin n} (h : i ≠ j) : f i + f j ≤ ∑ t, f t := by
  have u : ({i,j} : Finset (Fin n)) ⊆ univ := subset_univ _
  simpa [h] using (sum_le_sum_of_subset_of_nonneg u (fun k _ _ => hf k))

private theorem three_le {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i)
    {i j k : Fin n} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    f i + (f j + f k) ≤ ∑ t, f t := by
  have u : ({i,j,k} : Finset (Fin n)) ⊆ univ := subset_univ _
  simpa [a,b,c] using (sum_le_sum_of_subset_of_nonneg u (fun t _ _ => hf t))

private theorem incoming (ha : MoutsinasIsUnweightedDigraph A)
    (hr : r = moutsinasIndegree A - (diagonal (moutsinasIndegree A) - A)ᵀ *ᵥ g)
    {i : Fin n} (hi : 0 < r i) : ∃ j, A j i = 1 := by
  by_contra! h
  have hz (j) : A j i = 0 := (ha.1 j i).resolve_right (h j)
  have hd : moutsinasIndegree A i = 0 := by simp [moutsinasIndegree, hz]
  rw [hr, Pi.sub_apply, transpose_sub, diagonal_transpose, sub_mulVec,
    Pi.sub_apply, mulVec_diagonal, hd] at hi
  simp [mulVec, dotProduct, hz] at hi

private theorem at_least_one (ha : MoutsinasIsUnweightedDigraph A)
    {i j : Fin n} (h : A j i = 1) : 1 ≤ moutsinasIndegree A i := by
  rw [← h]
  exact single_le_sum (f := fun k => A k i) (fun k _ => arc_nonneg ha k i) (mem_univ j)

private theorem sole (ha : MoutsinasIsUnweightedDigraph A)
    {i j : Fin n} (e : A j i = 1) (hi : moutsinasIndegree A i < 2) :
    moutsinasIndegree A i = 1 ∧
    ∀ x : Fin n → ℝ, ∑ t, A t i * x t = x j := by
  have hz (t) (ht : t ≠ j) : A t i = 0 := by
    rcases ha.1 t i with h | h
    · exact h
    have u := two_le (f := fun k => A k i) (fun k => arc_nonneg ha k i) ht
    rw [h, e] at u
    unfold moutsinasIndegree at hi
    linarith
  constructor
  · unfold moutsinasIndegree
    rw [sum_eq_single_of_mem j (mem_univ _) (fun t _ ht => hz t ht), e]
  · intro x
    rw [sum_eq_single_of_mem j (mem_univ _) (fun t _ ht => by rw [hz t ht, zero_mul]), e, one_mul]

private theorem unit_pair (ha : MoutsinasIsUnweightedDigraph A)
    (hr : r = moutsinasIndegree A - (diagonal (moutsinasIndegree A) - A)ᵀ *ᵥ g)
    {i j : Fin n} (e : A j i = 1) (hi : moutsinasIndegree A i < 2) :
    r i = 1 - (g i - g j) := by
  obtain ⟨hd, hs⟩ := sole ha e hi
  rw [hr, Pi.sub_apply, transpose_sub, diagonal_transpose, sub_mulVec,
    Pi.sub_apply, mulVec_diagonal, hd, one_mul]
  rw [show (Aᵀ *ᵥ g) i = g j from hs g]

private theorem flow_le (ha : MoutsinasIsUnweightedDigraph A)
    (hb : ResidualBalance A r) (hp : ∀ i, 0 ≤ r i) (i : Fin n) :
    moutsinasIndegree A i * r i + r i ≤ ∑ t, r t := by
  rw [hb i, ← sum_erase_add _ (fun t => A i t * r t) (mem_univ i), ha.2 i, zero_mul, add_zero,
    ← sum_erase_add _ r (mem_univ i)]
  exact add_le_add_left (sum_le_sum (fun j _ => by
    rcases ha.1 i j with h | h <;> simp [h, hp j])) _

private theorem send_le (ha : MoutsinasIsUnweightedDigraph A)
    (hb : ResidualBalance A r) (hp : ∀ i, 0 ≤ r i) {i j : Fin n} (e : A j i = 1) :
    r i ≤ moutsinasIndegree A j * r j := by
  rw [hb j]
  have h := single_le_sum (f := fun t => A j t * r t)
    (fun t _ => mul_nonneg (arc_nonneg ha j t) (hp t)) (mem_univ i)
  rwa [e, one_mul] at h

private theorem big_source (ha : MoutsinasIsUnweightedDigraph A)
    (hr : r = moutsinasIndegree A - (diagonal (moutsinasIndegree A) - A)ᵀ *ᵥ g)
    (hb : ResidualBalance A r) (hp : ∀ i, 0 ≤ r i) (hs : ∑ t, r t < 3)
    {i : Fin n} (hi : 1 < r i) :
    ∃ j, 2 ≤ moutsinasIndegree A j ∧ r i ≤ moutsinasIndegree A j * r j := by
  obtain ⟨j, hj⟩ := incoming ha hr (show 0 < r i by linarith)
  have hij : i ≠ j := by rintro rfl; rw [ha.2] at hj; norm_num at hj
  have hji := send_le ha hb hp hj
  by_cases dj : 2 ≤ moutsinasIndegree A j
  · exact ⟨j, dj, hji⟩
  have hjp : 0 < r j := by by_contra! h; rw [le_antisymm h (hp j), mul_zero] at hji; linarith
  obtain ⟨k, hk⟩ := incoming ha hr hjp
  have he := (sole ha hk (lt_of_not_ge dj)).1
  rw [he, one_mul] at hji
  have hkj := send_le ha hb hp hk
  by_cases dk : 2 ≤ moutsinasIndegree A k
  · exact ⟨k, dk, hji.trans hkj⟩
  have hjk : j ≠ k := by rintro rfl; rw [ha.2] at hk; norm_num at hk
  by_cases hik : i = k
  · subst k
    linarith [unit_pair ha hr hj (lt_of_not_ge dk), unit_pair ha hr hk (lt_of_not_ge dj)]
  have hlow := mul_le_mul_of_nonneg_right (le_of_not_ge dk) (hp k)
  have hkp : 0 < r k := by linarith
  obtain ⟨l, hl⟩ := incoming ha hr hkp
  rw [(sole ha hl (lt_of_not_ge dk)).1, one_mul] at hkj
  linarith [three_le hp hij hik hjk]


/-- If the total is below three, a coordinate above one forces an
incoming vertex whose positive contribution exceeds all deficits. -/
private theorem no_peak (ha : MoutsinasIsUnweightedDigraph A)
    (hr : r = moutsinasIndegree A - (diagonal (moutsinasIndegree A) - A)ᵀ *ᵥ g)
    (hb : ResidualBalance A r) (hp : ∀ i, 0 ≤ r i) (hs : ∑ t, r t < 3) :
    ∀ i, r i ≤ 1 := by
  let d := moutsinasIndegree A
  let f := fun t => r t * (d t - r t)
  have hf : ∑ t, f t = 0 := pair_orth hr hb
  have hd (t) (h : 0 < r t) : 1 ≤ d t := by
    obtain ⟨u, hu⟩ := incoming ha hr h
    exact at_least_one ha hu
  have hgood (t) (h : r t ≤ 1) : 0 ≤ f t := by
    rcases (hp t).eq_or_lt with hh | hh
    · simp [f, ← hh]
    exact mul_nonneg (hp t) (sub_nonneg.mpr (h.trans (hd t hh)))
  intro a
  by_contra! ha'
  obtain ⟨i, _, hmax⟩ := exists_max_image univ r ⟨a, mem_univ _⟩
  have hi : 1 < r i := ha'.trans_le (hmax a (mem_univ a))
  have hdi := hd i (by linarith)
  have hsmall : 2 * r i < 3 := by
    have h : d i * r i + r i < 3 := (flow_le ha hb hp i).trans_lt hs
    nlinarith only [h, mul_le_mul_of_nonneg_right hdi (hp i)]
  obtain ⟨j, hdj, hj⟩ := big_source ha hr hb hp hs hi
  change 2 ≤ d j at hdj
  change r i ≤ d j * r j at hj
  have hj1 : r j < 1 := by
    have h : d j * r j + r j < 3 := (flow_le ha hb hp j).trans_lt hs
    linarith only [h, mul_le_mul_of_nonneg_right hdj (hp j)]
  have hij : i ≠ j := by rintro rfl; linarith
  have hfi : r i * (1 - r i) ≤ f i := mul_le_mul_of_nonneg_left
    (sub_le_sub_right hdi _) (hp i)
  by_cases hsecond : ∃ k, k ≠ i ∧ 1 < r k
  · obtain ⟨k, hki, hk⟩ := hsecond
    have hkj : k ≠ j := by rintro rfl; linarith
    have hsum : r i + (r k + r j) < 3 := (three_le hp hki.symm hij hkj).trans_lt hs
    have hrest : ∀ t, t ∉ ({i,k,j} : Finset (Fin n)) → 0 ≤ f t := by
      intro t ht
      simp only [mem_insert, mem_singleton, not_or] at ht
      apply hgood
      linarith [(three_le hp hki.symm (Ne.symm ht.1) (Ne.symm ht.2.1)).trans_lt hs]
    have hu := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,k,j} : Finset (Fin n)))
      (fun t _ ht => hrest t ht)
    rw [hf] at hu
    simp only [sum_insert (show i ∉ ({k,j} : Finset (Fin n)) by simp [hki.symm,hij]),
      sum_pair hkj] at hu
    have hfk : r i * (1 - r k) ≤ f k := by
      apply le_trans (mul_le_mul_of_nonpos_right (hmax k (mem_univ _)) (by linarith : 1 - r k ≤ 0))
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hd k (by linarith)) _) (hp k)
    have hfj : r i * (1 - r j) ≤ f j := by
      have h := mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hj1.le)
      dsimp [f]
      nlinarith only [h, mul_le_mul_of_nonneg_right (show 1 ≤ d j by linarith) (sq_nonneg (r j))]
    linarith only [hu, hfi, hfk, hfj,
      mul_pos (show 0 < r i by linarith) (sub_pos.mpr hsum)]
  · have hrest : ∀ t, t ∉ ({i,j} : Finset (Fin n)) → 0 ≤ f t := by
      intro t ht
      apply hgood
      by_contra! hn
      exact hsecond ⟨t, fun e => ht (by simp [e]), hn⟩
    have hu := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset (Fin n)))
      (fun t _ ht => hrest t ht)
    rw [hf, sum_pair hij] at hu
    have hfj : r i ≤ 2 * f j := by
      dsimp [f]
      nlinarith only [hj, mul_le_mul_of_nonneg_right
        (show 2 * r j ≤ d j by linarith) (hp j)]
    linarith only [hu, hfi, hfj, mul_pos (show 0 < r i by linarith) (sub_pos.mpr hsmall)]

private theorem gap (ha : MoutsinasIsUnweightedDigraph A)
    (hr : r = moutsinasIndegree A - (diagonal (moutsinasIndegree A) - A)ᵀ *ᵥ g)
    (hb : ResidualBalance A r) (hp : ∀ i, 0 ≤ r i)
    (hz : 0 < ∑ t, r t) (hs : ∑ t, r t < 3) : ∑ t, r t = 2 := by
  have hle := no_peak ha hr hb hp hs
  have hgood (i) : 0 ≤ r i * (moutsinasIndegree A i - r i) := by
    rcases (hp i).eq_or_lt with hi | hi
    · simp [← hi]
    obtain ⟨j, hj⟩ := incoming ha hr hi
    exact mul_nonneg (hp i) (sub_nonneg.mpr ((hle i).trans (at_least_one ha hj)))
  have hone (i) (hi : 0 < r i) : r i = 1 := by
    have hh := (sum_eq_zero_iff_of_nonneg (fun t _ => hgood t)).mp (pair_orth hr hb) i (mem_univ _)
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hi.ne')
    obtain ⟨j, hj⟩ := incoming ha hr hi
    exact le_antisymm (hle i) (he ▸ at_least_one ha hj)
  have hexi : ∃ i, 0 < r i := by
    by_contra! h
    exact hz.not_ge (sum_nonpos (fun i _ => h i))
  obtain ⟨i, hi⟩ := hexi
  obtain ⟨j, hj⟩ := incoming ha hr hi
  have hij : i ≠ j := by rintro rfl; rw [ha.2] at hj; norm_num at hj
  have hjp : 0 < r j := by
    by_contra! h
    have h' := send_le ha hb hp hj
    rw [le_antisymm h (hp j), mul_zero] at h'
    exact hi.not_ge h'
  have hi1 := hone i hi
  have hj1 := hone j hjp
  have he : ∑ t, r t = ∑ t ∈ ({i,j} : Finset (Fin n)), r t := by
    symm
    apply sum_subset (subset_univ _)
    intro k _ hk
    simp only [mem_insert, mem_singleton, not_or] at hk
    by_contra hn
    have hk1 := hone k (lt_of_le_of_ne (hp k) (Ne.symm hn))
    linarith [three_le hp hij (Ne.symm hk.1) (Ne.symm hk.2)]
  rw [he, sum_pair hij, hi1, hj1]
  norm_num


private theorem mass (hm : 0 < moutsinasArcCount A)
    (hr : r = moutsinasIndegree A - (diagonal (moutsinasIndegree A) - A)ᵀ *ᵥ g) :
    moutsinasForwardDemocracy A g * moutsinasArcCount A = ∑ t, r t := by
  unfold moutsinasForwardDemocracy
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hm.ne']
  have per (j : Fin n) : r j = (∑ i, A i j) - ∑ i, A i j * (g j - g i) := by
    rw [hr, Pi.sub_apply, transpose_sub, diagonal_transpose, sub_mulVec,
      Pi.sub_apply, mulVec_diagonal]
    simp only [moutsinasIndegree, sum_mul, mulVec, dotProduct, transpose_apply,
      mul_sub, sum_sub_distrib]
  simp_rw [per]
  rw [sum_sub_distrib, sum_comm (f := fun j i => A i j),
    sum_comm (f := fun j i => A i j * (g j - g i))]
  rfl

private theorem forward_gap (ha : MoutsinasIsUnweightedDigraph A)
    (hm : 0 < moutsinasArcCount A) (hg : MoutsinasIsForwardLevels A g) :
    MoutsinasAvoidsDemocracyIntervals (moutsinasArcCount A) (moutsinasForwardDemocracy A g) := by
  let r := moutsinasIndegree A - (diagonal (moutsinasIndegree A) - A)ᵀ *ᵥ g
  have hb : ResidualBalance A r := normal_eq hg rfl
  have hp := positive_residual ha (g := g) rfl hb
  have e := mass hm (g := g) (r := r) rfl
  rintro (⟨h₀,h₂⟩ | ⟨h₂,h₃⟩)
  · have h := (lt_div_iff₀ hm).mp h₂
    rw [e] at h
    have hpos := mul_pos h₀ hm
    rw [e] at hpos
    exact h.ne (gap ha (g := g) rfl hb hp hpos (by linarith))
  · have h := (div_lt_iff₀ hm).mp h₂
    have h' := (lt_div_iff₀ hm).mp h₃
    rw [e] at h h'
    exact h.ne' (gap ha (g := g) rfl hb hp (by linarith) h')

theorem wishpool_solution : wishpool_target_prop := by
  intro n A ha hm
  refine ⟨fun _ hg => forward_gap ha hm hg, ?_⟩
  intro g hg
  have ht : MoutsinasIsUnweightedDigraph Aᵀ :=
    ⟨fun i j => ha.1 j i, ha.2⟩
  have he : moutsinasArcCount Aᵀ = moutsinasArcCount A :=
    sum_comm
  rw [← he]
  exact forward_gap ht (he.symm ▸ hm) hg
