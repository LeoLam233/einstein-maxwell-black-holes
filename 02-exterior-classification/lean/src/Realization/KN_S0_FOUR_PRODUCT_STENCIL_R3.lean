import TOD2_REALIZATION_KN_S0_ACTUAL_TWO_METRIC_RICCI_BLOCK_R4
import TOD2_REALIZATION_KN_S0_ACTUAL_PRODUCT_ELECTRIC_STRESS_R2

/-! The two 2D estimates used in C30R are assembled in four
written coordinates (τ,r,q,φ). No mixed connection derivative
is kept and the sphere's varying slot is q, not φ. -/
namespace EMClassification.KNConverse
open scoped BigOperators
noncomputable section
set_option autoImplicit false

abbrev SeedIx := Fin 4

def seedRadial (i:SeedIx) : Bool := (i==0) || (i==1)
def seedInner (i:SeedIx) : KIx2 := if i=0 ∨ i=3 then 0 else 1

def seedFourFirst (f s f' s':ℝ) (k i j:SeedIx) : ℝ :=
  if seedRadial k && seedRadial i && seedRadial j then
    knTwoBlockMetricFirst (-1) f f' (seedInner k) (seedInner i) (seedInner j)
  else if !(seedRadial k || seedRadial i || seedRadial j) then
    knTwoBlockMetricFirst 1 s s' (seedInner k) (seedInner i) (seedInner j)
  else 0

def seedFourGamma (f s f' s':ℝ) (k i j:SeedIx) : ℝ :=
  if seedRadial k && seedRadial i && seedRadial j then
    knTwoBlockChristoffel (-1) f f' (seedInner k) (seedInner i) (seedInner j)
  else if !(seedRadial k || seedRadial i || seedRadial j) then
    knTwoBlockChristoffel 1 s s' (seedInner k) (seedInner i) (seedInner j)
  else 0

def seedFourGammaFirst (f s f' s' f'' s'':ℝ) (b k i j:SeedIx) : ℝ :=
  if seedRadial b && seedRadial k && seedRadial i && seedRadial j then
    knTwoBlockChristoffelFirst (-1) f f' f'' (seedInner b) (seedInner k) (seedInner i) (seedInner j)
  else if !(seedRadial b || seedRadial k || seedRadial i || seedRadial j) then
    knTwoBlockChristoffelFirst 1 s s' s'' (seedInner b) (seedInner k) (seedInner i) (seedInner j)
  else 0

theorem kn_seed_four_Christoffel_exact
    (f s f' s':ℝ) (F:f≠0) (S:s≠0) (k i j:SeedIx) :
    (∑ l:SeedIx,actualKNSeedProductInverse f s k l*
      (seedFourFirst f s f' s' i l j+seedFourFirst f s f' s' j l i-
       seedFourFirst f s f' s' l i j))/2=seedFourGamma f s f' s' k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four,actualKNSeedProductInverse,Matrix.diagonal_apply,
      seedFourFirst,seedFourGamma,seedInner,seedRadial,knTwoBlockMetricFirst,knTwoBlockChristoffel] <;>
    field_simp [F,S]

theorem kn_seed_four_Ricci_exact
    (f s f' s':ℝ) (F:f≠0) (S:s≠0) (i j:SeedIx) :
    (∑ k:SeedIx,let G := seedFourGamma f s f' s'
      let D := seedFourGammaFirst f s f' s' 2 (-2)
      D k k i j-D j k i k+(∑ l:SeedIx,(G k k l*G l i j-G k j l*G l i k)))=
      actualKNSeedCurvature f s i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four,seedFourGamma,seedFourGammaFirst,seedRadial,seedInner,
      knTwoBlockChristoffel,knTwoBlockChristoffelFirst,actualKNSeedCurvature] <;>
    field_simp [F,S] <;> ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_seed_four_Christoffel_exact
#print axioms EMClassification.KNConverse.kn_seed_four_Ricci_exact
