import Mathlib

open scoped Classical in
/-- Largest edge count of a simple r-uniform hypergraph on Fin n with no complete k-set. -/
noncomputable def e712CliqueExtremalNumber (n r k : ℕ) : ℕ :=
  let possibleEdges := (Finset.univ : Finset (Fin n)).powersetCard r
  let admissible := possibleEdges.powerset.filter fun edges =>
    ¬ ∃ vertices : Finset (Fin n),
      vertices.card = k ∧ vertices.powersetCard r ⊆ edges
  admissible.sup Finset.card

def wishpool_target_prop : Prop :=
  Filter.Tendsto (fun n : ℕ => (e712CliqueExtremalNumber n 4 5 : ℝ) / (n.choose 4 : ℝ))
    Filter.atTop (nhds (11 / 16 : ℝ))
