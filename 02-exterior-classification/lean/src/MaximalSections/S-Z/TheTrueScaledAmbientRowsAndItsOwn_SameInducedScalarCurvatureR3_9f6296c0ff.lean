import C30RTod5TheSameNativeEndGraphMetricAndItsTwoJetPricesPayItsOwnUnscaledFullScalarCurvature
import TOD4_GRAPH_ACTUAL_FILLING_TRUE_SHEAR_SYMBOL_SLOTS_R2
import TOD4_GRAPH_ACTUAL_TILTED_SAME_NATIVE_REPACK_R2
import TOD2_NORM_ACTUAL_ORDINARY_SECOND_PRODUCT_R2

namespace EMClassification.Tod4
open Set Matrix
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- The actual induced h is the spatial block of the native graph's
time shear, evaluated at its own immersed event. -/
def c30rTod5NativeScaledInducedMetric (G : Cov2) (u : SpaceModel→ℝ) : SpatialCov2 :=
  fun x=>actualFillingAdaptedSpatialMetric
    (actualFillingGraphShearedMetric (G (actualGraphTiltedRepackImmersion u x))
      (fun i=>normCutSpatialPartial u x i))

theorem c30rTod5_the_actual_sheared_graph_metric_has_the_same_original_four_physical_pullback_terms
    (g : Matrix Ix4 Ix4 ℝ) (p : Ix3→ℝ) (i j : Ix3) :
    actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric g p) i j =
      g i.succ j.succ+g i.succ 0*p j+g 0 j.succ*p i+g 0 0*p i*p j := by
  let T := actualFillingGraphTimeDirection
  let w := actualFillingGraphSlopeCovector p
  let A := actualRankA T w 1
  have a0 (k : Ix3) : A 0 k.succ=p k := by
    simp [A,actualRankA,rankTerm_slot,Matrix.one_apply,actualFillingGraphTimeDirection,
      actualFillingGraphSlopeCovector,T,w,Ne.symm (Fin.succ_ne_zero k)]
  have aS (l k : Ix3) : A l.succ k.succ=(if l=k then 1 else 0) := by
    simp [A,actualRankA,rankTerm_slot,Matrix.one_apply,actualFillingGraphTimeDirection,T]
  have L (z : Ix4) : (A.transpose*g) i.succ z=p i*g 0 z+g i.succ z := by
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp only [Matrix.transpose_apply,a0,aS,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change (1:ℝ) • ((A.transpose*g)*A) i.succ j.succ=_
  rw [one_smul,Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [L,a0,aS,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

private structure NativeEndScalarJet (f : SpaceModel→ℝ) (x : SpaceModel) (B : ℝ) : Prop where
  nonneg : 0≤B
  reg : ContDiffAt ℝ 2 f x
  value : |f x|≤B
  first : ∀ i,|normActualOrdinaryPartial f (endUnitAxis i) x|≤B
  second : ∀ i j,|normActualOrdinaryPartial (normActualOrdinaryPartial f (endUnitAxis i)) (endUnitAxis j) x|≤B

private theorem NativeEndScalarJet.add {f g : SpaceModel→ℝ} {x : SpaceModel} {A B : ℝ}
    (a : NativeEndScalarJet f x A) (b : NativeEndScalarJet g x B) :
    NativeEndScalarJet (fun y=>f y+g y) x (A+B) := by
  let P := @normActualOrdinaryPartial SpaceModel _ _
  refine ⟨add_nonneg a.nonneg b.nonneg,a.reg.add b.reg,(abs_add_le _ _).trans
    (add_le_add a.value b.value),?_,?_⟩
  · intro i
    rw [norm_actual_ordinary_partial_add _ _ x _ (a.reg.differentiableAt (by decide)) (b.reg.differentiableAt (by decide))]
    exact (abs_add_le _ _).trans (add_le_add (a.first i) (b.first i))
  · intro i j
    let v := endUnitAxis i
    let w := endUnitAxis j
    have germ : P (fun y=>f y+g y) v=ᶠ[𝓝 x] fun y=>P f v y+P g v y := by
      filter_upwards [a.reg.eventually (by decide),b.reg.eventually (by decide)] with y ay by'
      exact norm_actual_ordinary_partial_add f g y v (ay.differentiableAt (by decide)) (by'.differentiableAt (by decide))
    change |fderiv ℝ (P (fun y=>f y+g y) v) x w|≤_
    rw [germ.fderiv_eq]
    exact (by
      rw [show fderiv ℝ (fun y=>P f v y+P g v y) x w=
           P (P f v) w x+P (P g v) w x from
        norm_actual_ordinary_partial_add (P f v) (P g v) x w
          (norm_actual_ordinary_partial_C1 f x v a.reg)
          (norm_actual_ordinary_partial_C1 g x v b.reg)]
      exact (abs_add_le _ _).trans (add_le_add (a.second i j) (b.second i j)))

private theorem NativeEndScalarJet.mul {f g : SpaceModel→ℝ} {x : SpaceModel} {A B : ℝ}
    (a : NativeEndScalarJet f x A) (b : NativeEndScalarJet g x B) :
    NativeEndScalarJet (fun y=>f y*g y) x (4*A*B) := by
  have p := mul_nonneg a.nonneg b.nonneg
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) a.nonneg) b.nonneg,a.reg.mul b.reg,?_,?_,?_⟩
  · rw [abs_mul]
    have t := mul_le_mul a.value b.value (abs_nonneg _) a.nonneg
    nlinarith only [t,p]
  · intro i
    rw [norm_actual_ordinary_partial_mul _ _ x _ (a.reg.differentiableAt (by decide)) (b.reg.differentiableAt (by decide))]
    let D : (SpaceModel→ℝ)→SpaceModel→SpaceModel→ℝ := @normActualOrdinaryPartial SpaceModel _ _
    let w := endUnitAxis i
    have P₁ : |D f w x*g x|≤A*B := by
      rw [abs_mul]
      exact mul_le_mul (a.first i) b.value (abs_nonneg _) a.nonneg
    have P₂ : |f x*D g w x|≤A*B := by
      rw [abs_mul]
      exact mul_le_mul a.value (b.first i) (abs_nonneg _) a.nonneg
    have t := (abs_add_le (D f w x*g x) (f x*D g w x)).trans (add_le_add P₁ P₂)
    nlinarith only [t,p]
  · intro i j
    simpa only [mul_one] using norm_actual_ordinary_second_product_uniform_price
      f g x (endUnitAxis i) (endUnitAxis j) a.reg b.reg A B 1 1 a.nonneg b.nonneg
      zero_le_one zero_le_one (by norm_num) a.value b.value
      (by simpa using a.first i) (by simpa using a.first j)
      (by simpa using b.first i) (by simpa using b.first j)
      (by simpa using a.second i j) (by simpa using b.second i j)

/-- The actual graph induces its own C² metric and inverse price.
Original ambient entries are read on the actual graph, slopes are the
three first derivatives of its height, and positive pressure supplies
the missing Schur denominator. Thus neither a second metric nor a
supplied inverse derivative is used to bound its true intrinsic scalar. -/
theorem c30rTod5_the_actual_native_scaled_spacetime_and_its_same_height_pay_the_whole_original_graph_scalar_curvature
    (G : Cov2) (u : SpaceModel→ℝ) (O : Set SpaceModel) (Oo : IsOpen O)
    (uS : ContDiffOn ℝ ∞ u O)
    (M L S p₀ : ℝ) (Mp : 0≤M) (Lp : 0≤L) (Sp : 0≤S) (pP : 0<p₀)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G (actualGraphTiltedRepackImmersion u x) i j) O)
    (gJ : ∀ x∈O,∀ i j,
      let f := fun y=>G (actualGraphTiltedRepackImmersion u y) i j
      |f x|≤M ∧ (∀ d,|normCutSpatialPartial f x d|≤M) ∧
       ∀ d e,|fderiv ℝ (fun y=>normCutSpatialPartial f y d) x (endUnitAxis e)|≤M)
    (pJ : ∀ x∈O,∀ i,
      let f := fun y=>normCutSpatialPartial u y i
      |f x|≤L ∧ (∀ d,|normCutSpatialPartial f x d|≤L) ∧
       ∀ d e,|fderiv ℝ (fun y=>normCutSpatialPartial f y d) x (endUnitAxis e)|≤L)
    (ambient : ∀ x∈O,
      let g := G (actualGraphTiltedRepackImmersion u x)
      IsUnit g.det ∧ g.transpose=g ∧ (∀ i j,|g⁻¹ i j|≤S) ∧
        p₀≤ -((actualFillingGraphShearedMetric g (fun i=>normCutSpatialPartial u x i))⁻¹) 0 0)
    (positive : ∀ x∈O,∀ v : Tangent,v≠0→
      0<spinPhysicalQuadratic (c30rTod5NativeScaledInducedMetric G u x) v) :
    ∃ K≥0,∀ x∈O,|actualNativeFullScalarCurvature (c30rTod5NativeScaledInducedMetric G u) x|≤K := by
  let h := c30rTod5NativeScaledInducedMetric G u
  let g : SpaceModel→Matrix Ix4 Ix4 ℝ := fun y=>G (actualGraphTiltedRepackImmersion u y)
  let p (i : Ix3) := fun y=>normCutSpatialPartial u y i
  have ps (i : Ix3) : ContDiffOn ℝ ∞ (p i) O :=
    (uS.fderiv_of_isOpen Oo (by simp)).clm_apply contDiffOn_const
  have write (i j : Ix3) : (fun y=>h y i j) =
    (fun y=>g y i.succ j.succ+g y i.succ 0*p j y+g y 0 j.succ*p i y+(g y 0 0*p i y)*p j y) := by
    funext x
    exact c30rTod5_the_actual_sheared_graph_metric_has_the_same_original_four_physical_pullback_terms (g x) (fun i=>p i x) i j
  have hs (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>h y i j) O := by
    rw [write]
    exact (((gS i.succ j.succ).add ((gS i.succ 0).mul (ps j))).add
      ((gS 0 j.succ).mul (ps i))).add (((gS 0 0).mul (ps i)).mul (ps j))
  have sym (x : SpaceModel) (X : x∈O) (i j : Ix3) : h x i j=h x j i := by
    have G' (a b : Ix4) : g x a b=g x b a :=
      (congrArg (fun q : Matrix Ix4 Ix4 ℝ=>q a b) (ambient x X).2.1).symm
    have a := congrFun (write i j) x
    have b := congrFun (write j i) x
    rw [a,b,G' j.succ i.succ,G' j.succ 0,G' 0 i.succ]
    ring
  let A := M+4*M*L+4*M*L+4*(4*M*L)*L
  have AJ (x : SpaceModel) (X : x∈O) (i j : Ix3) : NativeEndScalarJet (fun y=>h y i j) x A := by
    have BG (a b : Ix4) : NativeEndScalarJet (fun y=>g y a b) x M :=
      ⟨Mp,((gS a b).contDiffAt (Oo.mem_nhds X)).of_le (by simp),(gJ x X a b).1,
        (gJ x X a b).2.1,(gJ x X a b).2.2⟩
    have BP (a : Ix3) : NativeEndScalarJet (p a) x L :=
      ⟨Lp,((ps a).contDiffAt (Oo.mem_nhds X)).of_le (by simp),(pJ x X a).1,
        (pJ x X a).2.1,(pJ x X a).2.2⟩
    rw [write]
    exact (((BG i.succ j.succ).add ((BG i.succ 0).mul (BP j))).add ((BG 0 j.succ).mul (BP i))).add
      (((BG 0 0).mul (BP i)).mul (BP j))
  let U := S*(1+3*L)
  let H := S+U^2/p₀
  have H₀ : 0≤H := by dsimp only [H]; positivity
  have I (x : SpaceModel) (X : x∈O) (i j : Ix3) : |((h x)⁻¹) i j|≤H := by
    let K := actualFillingGraphShearedMetric (g x) (fun i=>p i x)
    let B := actualRankB actualFillingGraphTimeDirection (actualFillingGraphSlopeCovector (fun i=>p i x))
    obtain ⟨d,sg,Sg,Pg⟩ := ambient x X
    have is : ((g x)⁻¹).transpose=(g x)⁻¹ := by rw [Matrix.transpose_nonsing_inv,sg]
    have sh := actualFilling_graph_shear_pressure_no_rescale (g x) (fun i=>p i x) d
    have kb : K⁻¹=B*(g x)⁻¹*B.transpose := sh.2
    have sk : (K⁻¹).transpose=K⁻¹ := by
      rw [kb]
      simp only [transpose_mul,transpose_transpose,is]
      rw [mul_assoc]
    have jj := actualFilling_actual_graph_shear_inverse_physical_slots (g x) (fun i=>p i x) d is
    have n : K⁻¹ 0 0<0 := by change p₀≤ -(K⁻¹ 0 0) at Pg; linarith only [Pg,pP]
    have uinv (i : Ix3) : |K⁻¹ i.succ 0|≤U := by
      have q : |∑ j : Ix3,(g x)⁻¹ i.succ j.succ*p j x|≤3*(S*L) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _≤∑ _j : Ix3,S*L := Finset.sum_le_sum (fun j _=>by
            rw [abs_mul]
            exact mul_le_mul (Sg _ _) (pJ x X j).1 (abs_nonneg _) Sp)
          _=_ := by simp
      change |K⁻¹ i.succ 0|≤S*(1+3*L)
      rw [jj.2.1 i]
      have R := abs_sub ((g x)⁻¹ i.succ 0) (∑ j : Ix3,(g x)⁻¹ i.succ j.succ*p j x)
      nlinarith only [R,q,Sg i.succ 0]
    have V (i : Ix3) : |K⁻¹ 0 i.succ|≤U := by
      rw [show K⁻¹ 0 i.succ=K⁻¹ i.succ 0 from congrArg (fun q:Matrix Ix4 Ix4 ℝ=>q i.succ 0) sk]
      exact uinv i
    have block := actualFilling_adapted_spatial_symbol_is_induced_inverse K
      (sh.1.symm ▸ d) n.ne
    have E : ((h x)⁻¹) i j=K⁻¹ i.succ j.succ-K⁻¹ i.succ 0*K⁻¹ 0 j.succ/K⁻¹ 0 0 :=
      (congrArg (fun q : Matrix Ix3 Ix3 ℝ=>q i j) block).symm
    have Q : |K⁻¹ i.succ 0*K⁻¹ 0 j.succ/K⁻¹ 0 0|≤U^2/p₀ := by
      rw [abs_div,abs_mul]
      have sn : p₀≤|K⁻¹ 0 0| := by rwa [abs_of_neg n]
      calc
        _≤(U*U)/|K⁻¹ 0 0| :=
          div_le_div_of_nonneg_right (mul_le_mul (uinv i) (V j) (abs_nonneg _)
            ((abs_nonneg _).trans (uinv i))) (abs_nonneg _)
        _≤U^2/p₀ := by
          rw [pow_two]
          exact div_le_div_of_nonneg_left (mul_self_nonneg _) pP sn
    rw [E]
    refine (abs_sub _ _).trans (add_le_add ?_ Q)
    rw [jj.2.2 i j]
    exact Sg _ _
  let B := 9*H^2*A
  let Γ := (9/2)*H*A
  let Γ₁ := (9/2)*(B*A+H*A)
  let C := 27*(2*Γ₁+6*Γ^2)*H
  have A₀ : 0≤A := by dsimp only [A]; positivity
  have C₀ : 0≤C := by dsimp only [C,Γ₁,Γ,B]; positivity
  refine ⟨C,C₀,?_⟩
  exact c30rTod5_the_same_original_end_metric_two_jet_and_inverse_value_pay_its_full_native_scalar_curvature
    h O Oo hs sym positive H A A H₀ A₀ I (fun x X i j d=>(AJ x X i j).first d)
      (fun x X i j d e=>(AJ x X i j).second d e)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_sheared_graph_metric_has_the_same_original_four_physical_pullback_terms
#print axioms EMClassification.Tod4.c30rTod5_the_actual_native_scaled_spacetime_and_its_same_height_pay_the_whole_original_graph_scalar_curvature