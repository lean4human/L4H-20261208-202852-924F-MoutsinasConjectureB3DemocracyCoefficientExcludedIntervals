import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul

open Matrix

/-- The adjacency matrix of a loopless simple digraph with unit arc weights. -/
def MoutsinasIsUnweightedDigraph {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i, A i i = 0)

/-- The in-degree of vertex j. -/
def moutsinasIndegree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ i, A i j

/-- The Euclidean residual for the transposed in-degree Laplacian. -/
noncomputable def moutsinasForwardResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  let M := (Matrix.diagonal (moutsinasIndegree A) - A)ᵀ
  ‖(WithLp.toLp 2 (M *ᵥ x - moutsinasIndegree A) : EuclideanSpace ℝ (Fin n))‖

/-- A least-squares minimizer of minimum Euclidean norm. -/
def MoutsinasIsForwardLevels {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) : Prop :=
  (∀ x, moutsinasForwardResidual A g ≤ moutsinasForwardResidual A x) ∧
    ∀ x, (∀ y, moutsinasForwardResidual A x ≤ moutsinasForwardResidual A y) →
      ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖

/-- The number of arcs, expressed as a real sum of the binary adjacency entries. -/
def moutsinasArcCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j

/-- One minus the mean of destination level minus source level over the arcs. -/
noncomputable def moutsinasForwardDemocracy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) : ℝ :=
  1 - (∑ i, ∑ j, A i j * (g j - g i)) / moutsinasArcCount A

/-- Backward democracy uses the forward levels and coefficient of the reversed graph. -/
noncomputable def moutsinasBackwardDemocracy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (γ : Fin n → ℝ) : ℝ :=
  moutsinasForwardDemocracy Aᵀ γ

def MoutsinasAvoidsDemocracyIntervals (m η : ℝ) : Prop :=
  η ∉ Set.Ioo 0 (2 / m) ∪ Set.Ioo (2 / m) (3 / m)

/-- Moutsinas et al., arXiv:1908.04358v4, Conjecture B.3, first sentence. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    MoutsinasIsUnweightedDigraph A →
    0 < moutsinasArcCount A →
    (∀ g, MoutsinasIsForwardLevels A g →
      MoutsinasAvoidsDemocracyIntervals (moutsinasArcCount A) (moutsinasForwardDemocracy A g)) ∧
    (∀ γ, MoutsinasIsForwardLevels Aᵀ γ →
      MoutsinasAvoidsDemocracyIntervals (moutsinasArcCount A) (moutsinasBackwardDemocracy A γ))
