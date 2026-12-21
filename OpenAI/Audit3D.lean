import AreaLaw.S03_InitialBox.BufferDiscount3D
import OpenAI.Cylinder3D

/-!
# Axiom audit of the three-dimensional theorems

`#print axioms` for the theorems proved about the statements of `OpenAI.Statements3D`,
confirming that each depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

-- Target B.1: cylinders over a planar domain.
#print axioms OpenAI.cylinderAreaLawOfPlanar3D
#print axioms OpenAI.cylinderAreaLaw3D

-- Open problem C.2: the weight budget of Lemma 3.2 with a quadratic weight.
#print axioms AreaLaw.eight_mul_le_sum_sq_mul_sq
#print axioms AreaLaw.exists_one_fourth_lt_of_sq_weight
