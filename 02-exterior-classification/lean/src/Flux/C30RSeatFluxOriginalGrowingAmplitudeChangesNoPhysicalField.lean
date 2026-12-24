import _native_ldh_flux_15.C30RSeatFluxPhysicalSign
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Calibrating a growing test spinor by a fixed physical mass scales
its regularized amplitude squared, both switched currents, and the
larger-sphere derivative term by precisely the same positive constant.
The original metric, Hodge fields, area, and angular coordinates stay
unchanged. This is a consumer of the original outgoing law, not a mass
normalization of spacetime. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry
open EMClassification.PairedFlux
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

theorem the_same_two_switched_Maxwell_currents_are_exactly_quadratic_under_a_common_test_amplitude
    (S:ActualPairSlot) (E X:V3) (b v w c:ℝ) :
    testCurrent S E X b (c*v) (c*w)=c^2 • testCurrent S E X b v w := by
  let d:=c^2
  have d0:0≤d:=sq_nonneg c
  have a:(c*v)^2-(c*w)^2=d*(v^2-w^2):=by dsimp [d];ring
  have s:(c*v)^2+(c*w)^2=d*(v^2+w^2):=by dsimp [d];ring
  have ss:S.t*(d*(v^2+w^2))=d*(S.t*(v^2+w^2)):=by ring
  have mx (x y:ℝ):max (d*x) (d*y)=d*max x y:=by
    rcases le_total x y with h|h
    · rw [max_eq_right (mul_le_mul_of_nonneg_left h d0),max_eq_right h]
    · rw [max_eq_left (mul_le_mul_of_nonneg_left h d0),max_eq_left h]
  funext i
  simp only [testCurrent,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,a,s,ss,mx]
  change _= d*_
  ring

theorem the_original_integrated_outgoing_scalar_law_accepts_any_positive_common_seed_calibration_with_the_same_physical_metric_fields_and_area
    {I U:Type*} [TopologicalSpace U] [MeasurableSpace U] (m:Measure U) {B:Filter I}
    (S:I×U→ActualPairSlot) (E X n:I×U→V3) (b ell d area:I×U→ℝ)
    (faceArea c:ℝ) (cp:0<c) (v w:I×U→ℝ) :
    let F:=B ×ˢ (⊤:Filter U)
    let Θ:=fun (j:I×U) (V W:ℝ)=>dot3 (n j) (testCurrent (S j) (E j) (X j) (b j) V W)
    (∀V W:I×U→ℝ,(∀ᶠi in B,Continuous (fun ω=>V (i,ω)) ∧ Continuous (fun ω=>W (i,ω)))→Tendsto (fun j=>(V j)^2-ell j) F (𝓝 0)→Tendsto (fun j=>(W j)^2) F (𝓝 0)→
       (∀ᶠj in F,(S j).t*((V j)^2+(W j)^2)≤(V j)^2-(W j)^2) ∧
       Tendsto (fun j=>Θ j (V j) (W j)-2*d j) F (𝓝 0) ∧ Tendsto area F (𝓝 faceArea) ∧
       (∀ᶠi in B, Integrable (fun ω=>area (i,ω)*(Θ (i,ω) (V (i,ω)) (W (i,ω))-2*d (i,ω))) m) ∧
       Tendsto (fun i=>∫ω,area (i,ω)*(Θ (i,ω) (V (i,ω)) (W (i,ω))-2*d (i,ω)) ∂m) B (𝓝 0)) →
    (∀ᶠi in B,Continuous (fun ω=>v (i,ω)) ∧ Continuous (fun ω=>w (i,ω))) →
    Tendsto (fun j=>(v j)^2-c*ell j) F (𝓝 0) → Tendsto (fun j=>(w j)^2) F (𝓝 0) →
    (∀ᶠj in F,(S j).t*((v j)^2+(w j)^2)≤(v j)^2-(w j)^2) ∧
    Tendsto (fun j=>Θ j (v j) (w j)-2*(c*d j)) F (𝓝 0) ∧ Tendsto area F (𝓝 faceArea) ∧
    (∀ᶠi in B,Integrable (fun ω=>area (i,ω)*(Θ (i,ω) (v (i,ω)) (w (i,ω))-2*(c*d (i,ω)))) m) ∧
    Tendsto (fun i=>∫ω,area (i,ω)*(Θ (i,ω) (v (i,ω)) (w (i,ω))-2*(c*d (i,ω))) ∂m) B (𝓝 0) := by
  intro F Θ law vc vp wp
  let a:=Real.sqrt c
  have ap:0<a:=Real.sqrt_pos.2 cp
  have aq:a^2=c:=Real.sq_sqrt cp.le
  let V:=fun j=>v j/a
  let W:=fun j=>w j/a
  have sqV (j:I×U):(V j)^2=(v j)^2/c:=by rw [show V j=v j/a from rfl,div_pow,aq]
  have sqW (j:I×U):(W j)^2=(w j)^2/c:=by rw [show W j=w j/a from rfl,div_pow,aq]
  have vn:Tendsto (fun j=>(V j)^2-ell j) F (𝓝 0):=by
    have l:=vp.div_const c
    rw [zero_div] at l
    apply l.congr
    intro j
    rw [sqV]
    field_simp [cp.ne']
  have wscaled:Tendsto (fun j=>(w j)^2/c) F (𝓝 0):=by
    simpa only [zero_div] using wp.div_const c
  have wn:Tendsto (fun j=>(W j)^2) F (𝓝 0):=
    wscaled.congr (fun j=>(sqW j).symm)
  have normC:∀ᶠi in B,Continuous (fun ω=>V (i,ω)) ∧ Continuous (fun ω=>W (i,ω)):=
    vc.mono (fun i hi=>⟨hi.1.div_const a,hi.2.div_const a⟩)
  obtain ⟨order,lim,vol,int,out⟩:=law V W normC vn wn
  let raw:=fun j=>Θ j (V j) (W j)-2*d j
  let big:=fun j=>Θ j (v j) (w j)-2*(c*d j)
  have norm (j:I×U):big j=c*raw j:=by
    have hv:a*V j=v j:=by change a*(v j/a)=v j;field_simp [ap.ne']
    have hw:a*W j=w j:=by change a*(w j/a)=w j;field_simp [ap.ne']
    have e:=the_same_two_switched_Maxwell_currents_are_exactly_quadratic_under_a_common_test_amplitude
      (S j) (E j) (X j) (b j) (V j) (W j) a
    rw [hv,hw,aq] at e
    change dot3 (n j) (testCurrent (S j) (E j) (X j) (b j) (v j) (w j))-2*(c*d j)=
      c*(dot3 (n j) (testCurrent (S j) (E j) (X j) (b j) (V j) (W j))-2*d j)
    rw [e]
    simp [dot3,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three] <;> ring
  have rate:Tendsto big F (𝓝 0):=by
    have h:=lim.const_mul c
    rw [mul_zero] at h
    exact h.congr (fun j=>(norm j).symm)
  have ord:∀ᶠj in F,(S j).t*((v j)^2+(w j)^2)≤(v j)^2-(w j)^2:=by
    filter_upwards [order] with j hj
    rw [sqV,sqW,←add_div,←sub_div,←mul_div_assoc] at hj
    exact (div_le_div_iff_of_pos_right cp).mp hj
  have wt (i:I) (ω:U):area (i,ω)*big (i,ω)=c*(area (i,ω)*raw (i,ω)):=by rw [norm];ring
  have int₂:∀ᶠi in B,Integrable (fun ω=>area (i,ω)*big (i,ω)) m:=by
    filter_upwards [int] with i hi
    rw [funext (wt i)]
    exact hi.const_mul c
  have res:Tendsto (fun i=>∫ω,area (i,ω)*big (i,ω) ∂m) B (𝓝 0):=by
    have l:=out.const_mul c
    rw [mul_zero] at l
    apply l.congr
    intro i
    rw [funext (wt i),integral_const_mul]
  exact ⟨ord,rate,vol,int₂,res⟩

#print axioms the_same_two_switched_Maxwell_currents_are_exactly_quadratic_under_a_common_test_amplitude
#print axioms the_original_integrated_outgoing_scalar_law_accepts_any_positive_common_seed_calibration_with_the_same_physical_metric_fields_and_area
end
end EMClassification.Tod3.C30RSeatFlux
