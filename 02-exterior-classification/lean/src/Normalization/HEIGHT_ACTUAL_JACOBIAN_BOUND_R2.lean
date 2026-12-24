import TOD2_NORM_HEIGHT_RESIDUAL_C2_R5

/-! Differentiate the actual nonlinear height path in the
endpoint parameter, then apply the same integrated inverse.
A derivative of an arbitrarily chosen comparison graph is not
substituted for the derivative of the height actually solved. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 3500000
local notation "X" => (ℝ×ℝ)

def heightHorizontalSlope (F : HeightPhase→ℝ) (hc : Continuous (fderiv ℝ F))
    (q : HeightParameters) (u : X) : HeightPath :=
  ⟨fun t=>fderiv ℝ F (heightLift q t) (0,(u,0)),
    (hc.comp (heightLift q).continuous).clm_apply continuous_const⟩

theorem heightVolterra_one_product (a b : HeightPath) :
    heightVolterra (1:HeightPath) (a*b)=heightVolterra a b := by
  apply ContinuousMap.ext
  intro t
  change heightPrimitive (1:HeightPath) (a*b) t.val=heightPrimitive a b t.val
  unfold heightPrimitive
  simp only [ContinuousMap.one_apply,ContinuousMap.mul_apply,one_mul]

theorem heightResidual_true_all_directions
    (F : HeightPhase→ℝ) (hF : ContDiff ℝ (1+1) F) (q : HeightParameters)
    (u : X) (v : HeightPath) :
    let hc := ((contDiff_succ_iff_fderiv.mp hF).2.2).continuous
    fderiv ℝ (heightResidual F hF.continuous) q (u,v)=
      v-(heightVolterra (1:HeightPath) (heightHorizontalSlope F hc q u)+
        heightVolterra (heightVerticalSlope F hc q) v) := by
  intro hc
  let J := heightVolterra (1:HeightPath)
  let A := heightVerticalSlope F hc q
  let C := heightHorizontalSlope F hc q u
  let M := GeodesicPath.pointwiseActionL (GeodesicPath.pathPostcompose (fderiv ℝ F) hc (heightLift q))
  let R := ContinuousLinearMap.snd ℝ X HeightPath-J.comp (M.comp heightLiftLinear)
  have L : HasFDerivAt heightLift heightLiftLinear q := heightLiftLinear.hasFDerivAt.const_add _
  have P : HasFDerivAt (GeodesicPath.pathPostcompose F hF.continuous) M (heightLift q) :=
    GeodesicPath.pathPostcompose_hasFDerivAt_of_continuousDerivative F hF.continuous
      (hF.differentiable (by decide)) hc _
  have d : HasFDerivAt (heightResidual F hF.continuous) R q :=
    hasFDerivAt_snd.sub (J.hasFDerivAt.comp q (P.comp q L))
  have Q : M (heightLiftLinear (u,v))=C+A*v := by
    apply ContinuousMap.ext
    intro t
    have P : (M (heightLiftLinear (u,v))) t=
        fderiv ℝ F (heightLift q t) (heightLiftLinear (u,v) t) :=
      GeodesicPath.pointwiseAction_apply _ _ _
    rw [P,heightLiftLinear_apply]
    change fderiv ℝ F (heightLift q t) ((0,(u,v t)):HeightPhase)=C t+A t*v t
    have q : ((0,(u,v t)):HeightPhase)=(0,(u,0))+v t • ((0,(0,1)):HeightPhase) := by
      change (0,(u,v t))=(0,(u,0))+(v t*(0:ℝ),(v t • (0:X),v t*(1:ℝ)))
      simp
    rw [q,map_add,map_smul,smul_eq_mul]
    change C t+v t*A t=_
    rw [mul_comm (v t)]
  rw [d.fderiv]
  change v-J (M (heightLiftLinear (u,v)))=_
  rw [Q,map_add,heightVolterra_one_product]

theorem actual_height_graph_derivative_pays_vertical_L1
    (F : HeightPhase→ℝ) (hF : ContDiff ℝ (1+1) F) (Y : X→HeightPath) (x u : X)
    (reg : DifferentiableAt ℝ Y x)
    (roots : ∀ᶠ y in 𝓝 x,heightResidual F hF.continuous (y,Y y)=0)
    (small : let hc := ((contDiff_succ_iff_fderiv.mp hF).2.2).continuous
      timeIntegralBudget (heightVerticalSlope F hc (x,Y x))≤1/2) :
    let hc := ((contDiff_succ_iff_fderiv.mp hF).2.2).continuous
    ‖fderiv ℝ Y x u‖≤2*timeIntegralBudget (heightHorizontalSlope F hc (x,Y x) u) := by
  intro hc
  let A := heightVerticalSlope F hc (x,Y x)
  let C := heightHorizontalSlope F hc (x,Y x) u
  let v := fderiv ℝ Y x u
  let Q := fun y=>(y,Y y)
  let P := (ContinuousLinearMap.id ℝ X).prod (fderiv ℝ Y x)
  let h := heightResidual F hF.continuous
  have q : HasFDerivAt Q P x := (hasFDerivAt_id x).prodMk reg.hasFDerivAt
  have d : HasFDerivAt h (fderiv ℝ h (x,Y x)) (x,Y x) :=
    ((heightResidual_contDiff_two F hF).differentiable (by decide) _).hasFDerivAt
  have e := d.comp x q
  have w : HasFDerivAt (h∘Q) (0:X→L[ℝ]HeightPath) x :=
    (hasFDerivAt_const (0:HeightPath) x).congr_of_eventuallyEq roots
  have z : fderiv ℝ h (x,Y x) (u,v)=0 :=
    congrArg (fun f:X→L[ℝ]HeightPath=>f u) (e.unique w)
  have e' : fderiv ℝ h (x,Y x) (u,v)=v-(heightVolterra (1:HeightPath) C+heightVolterra A v) :=
    heightResidual_true_all_directions F hF (x,Y x) u v
  rw [z] at e'
  have eq : v=heightVolterra A v+heightVolterra C (1:HeightPath) := by
    apply sub_eq_zero.mp
    have h₁ : heightVolterra (1:HeightPath) C=heightVolterra C (1:HeightPath) := by
      rw [←heightVolterra_one_product C (1:HeightPath),mul_one]
    rw [h₁] at e'
    rw [add_comm]
    exact e'.symm
  exact height_actual_variation_bound A C v small eq

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.heightResidual_true_all_directions
#print axioms EMClassification.RadialLiftIVP.actual_height_graph_derivative_pays_vertical_L1
