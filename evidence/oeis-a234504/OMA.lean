import OMAStatements.S_oeis_a234504
import Final

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a234504.main) := by
  exact Sun.counterexample
#print axioms OMA.disproof
