import TOD2_REALIZATION_KN_S0_FOUR_PRODUCT_ACTUAL_CONNECTION_R3

/-! The radial/sphere differential identities are genuine derivatives
of the same four-dimensional Christoffel. This is the physical
Ricci of the exact product metric used at the regular s=0 endpoint. -/
namespace EMClassification.KNConverse
open Set Filter Function
open EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem seed_fourGamma_chartPartial
    (f s f' s':ℝ→ℝ) (x:SpaceTimeModel)
    (hf:HasDerivAt f (f' (axisRead 1 x)) (axisRead 1 x))
    (hs:HasDerivAt s (s' (axisRead 2 x)) (axisRead 2 x))
    (hff:HasDerivAt f' 2 (axisRead 1 x)) (hss:HasDerivAt s' (-2) (axisRead 2 x))
    (F:f (axisRead 1 x)≠0) (S:s (axisRead 2 x)≠0) (b k i j:SeedIx) :
    chartPartial (fun y=>seedFourGamma (f (axisRead 1 y)) (s (axisRead 2 y))
      (f' (axisRead 1 y)) (s' (axisRead 2 y)) k i j) x b=
      seedFourGammaFirst (f (axisRead 1 x)) (s (axisRead 2 x))
        (f' (axisRead 1 x)) (s' (axisRead 2 x)) 2 (-2) b k i j := by
  by_cases hr : (seedRadial k && seedRadial i && seedRadial j)=true
  · have hk : seedRadial k=true := by grind
    have hi : seedRadial i=true := by grind
    have hj : seedRadial j=true := by grind
    have v := kn_sZero_two_block_varying_connection_derivative (-1) _ f f' 2 hf hff F
      (seedInner k) (seedInner i) (seedInner j)
    have q := seed_actual_chartPartial_of_axis_composition _ _ x 1 b v
    simp only [seedFourGamma,hr,ite_true]
    rw [q]
    unfold seedFourGammaFirst
    rw [hk,hi,hj]
    fin_cases b <;> simp [seedRadial,seedInner,knTwoBlockChristoffelFirst]
  · by_cases ha : (!(seedRadial k || seedRadial i || seedRadial j))=true
    · have hk : seedRadial k=false := by grind
      have hi : seedRadial i=false := by grind
      have hj : seedRadial j=false := by grind
      have v := kn_sZero_two_block_varying_connection_derivative 1 _ s s' (-2) hs hss S
        (seedInner k) (seedInner i) (seedInner j)
      have q := seed_actual_chartPartial_of_axis_composition _ _ x 2 b v
      have G₀ : (fun y=>seedFourGamma (f (axisRead 1 y)) (s (axisRead 2 y))
          (f' (axisRead 1 y)) (s' (axisRead 2 y)) k i j)=
          (fun y=>knTwoBlockChristoffel 1 (s (axisRead 2 y)) (s' (axisRead 2 y))
            (seedInner k) (seedInner i) (seedInner j)) := by
        funext y
        simp [seedFourGamma,hr,ha]
      rw [G₀,q]
      unfold seedFourGammaFirst
      rw [hk,hi,hj]
      fin_cases b <;> simp [seedRadial,seedInner,knTwoBlockChristoffelFirst]
    · have Z (b:SeedIx) :
          ((seedRadial b && seedRadial k && seedRadial i && seedRadial j)=true → False) ∧
          ((!(seedRadial b || seedRadial k || seedRadial i || seedRadial j))=true → False) := by grind
      have G₀ : (fun y=>seedFourGamma (f (axisRead 1 y)) (s (axisRead 2 y))
          (f' (axisRead 1 y)) (s' (axisRead 2 y)) k i j)=(fun _:SpaceTimeModel=>(0:ℝ)) := by
        funext y
        simp [seedFourGamma,hr,ha]
      rw [G₀]
      unfold seedFourGammaFirst
      split_ifs with K L
      · exact ((Z b).1 K).elim
      · exact ((Z b).2 L).elim
      · simp [chartPartial]

theorem seed_actual_physical_product_Ricci
    (f s f' s':ℝ→ℝ) (Ω:Set SpaceTimeModel) (hΩ:IsOpen Ω)
    (hf:∀ y∈Ω,HasDerivAt f (f' (axisRead 1 y)) (axisRead 1 y))
    (hs:∀ y∈Ω,HasDerivAt s (s' (axisRead 2 y)) (axisRead 2 y))
    (F:∀ y∈Ω,f (axisRead 1 y)≠0) (S:∀ y∈Ω,s (axisRead 2 y)≠0)
    (x:SpaceTimeModel) (hx:x∈Ω)
    (hff:HasDerivAt f' 2 (axisRead 1 x)) (hss:HasDerivAt s' (-2) (axisRead 2 x))
    (i j:SeedIx) :
    ricci (seedPhysicalProductField f s) x i j=
      actualKNSeedCurvature (f (axisRead 1 x)) (s (axisRead 2 x)) i j := by
  let G := seedPhysicalProductField f s
  let L := fun y=>seedFourGamma (f (axisRead 1 y)) (s (axisRead 2 y)) (f' (axisRead 1 y)) (s' (axisRead 2 y))
  have L0 (a b c:SeedIx) :
      (fun y=>christoffel G y a b c)=ᶠ[𝓝 x] (fun y=>L y a b c) :=
    (show ∀ᶠ y in 𝓝 x,y∈Ω from hΩ.mem_nhds hx).mono fun y e=>seed_physical_product_actual_Christoffel f s f' s' y
      (hf y e) (hs y e) (F y e) (S y e) a b c
  have LC (a b c:SeedIx) : christoffel G x a b c=L x a b c := (L0 a b c).eq_of_nhds
  have LA (d a b c:SeedIx) :
      chartPartial (fun y=>christoffel G y a b c) x d=
        seedFourGammaFirst (f (axisRead 1 x)) (s (axisRead 2 x))
          (f' (axisRead 1 x)) (s' (axisRead 2 x)) 2 (-2) d a b c := by
    simp only [chartPartial]
    rw [(L0 a b c).fderiv_eq]
    exact seed_fourGamma_chartPartial f s f' s' x (hf x hx) (hs x hx) hff hss (F x hx) (S x hx) d a b c
  change ricci G x i j=_
  unfold ricci
  simp_rw [LA,LC]
  exact kn_seed_four_Ricci_exact _ _ _ _ (F x hx) (S x hx) i j

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.seed_fourGamma_chartPartial
#print axioms EMClassification.KNConverse.seed_actual_physical_product_Ricci
