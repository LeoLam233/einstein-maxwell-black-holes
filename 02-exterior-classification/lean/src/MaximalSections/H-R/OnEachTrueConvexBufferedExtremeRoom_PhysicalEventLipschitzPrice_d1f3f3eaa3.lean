import C30RTod5TheUniversalPhysicalSlopeCurrentIsSmoothInTheTrueMatrixAndConormalAndHasUniformDerivativesOnEachCompactRegularPriceBookR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "M4" => Matrix Ix4 Ix4 ℝ

private theorem tod5_original_universal_conormal_pressure_is_smooth_where_the_own_matrix_is_negative
    (D:Set Tod5PhysicalMatrixAndGraphSlope)
    (d:D={a:Tod5PhysicalMatrixAndGraphSlope|a.1.det<0}):
    IsOpen D ∧ ContDiffOn ℝ ∞ c30rTod5OwnMatrixConormalPressure D:=by
  subst D
  let T:=Tod5PhysicalMatrixAndGraphSlope
  let D:Set T:={x|x.1.det<0}
  let P:=c30rTod5OwnMatrixConormalPressure
  let G:T→M4:=Prod.fst
  let Q:T→M4:=fun a=>(G a)⁻¹
  let p (i:Ix3)(a:T):ℝ:=a.2 i
  let pr₁ (i:Ix4):M4→L[ℝ](Ix4→ℝ):=ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>Ix4→ℝ) i
  let pr₂ (j:Ix4):(Ix4→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>ℝ) j
  let proj(i j:Ix4):M4→L[ℝ]ℝ:=(pr₂ j).comp (pr₁ i)
  have g(i j:Ix4):ContDiff ℝ ∞ (fun a:T=>G a i j):=
    (proj i j).contDiff.comp contDiff_fst
  have d:ContDiff ℝ ∞ (fun a:T=>(G a).det):=by
    apply contDiffOn_univ.mp
    exact actualMatrix_det_contDiffOn _ G (fun i j=>(g i j).contDiffOn)
  have od:IsOpen D:=isOpen_lt d.continuous continuous_const
  have nz(a:T)(ha:a∈D):(G a).det≠0:=(show (G a).det<0 from ha).ne
  have q(i j:Ix4):ContDiffOn ℝ ∞ (fun a:T=>Q a i j) D:=
    actualMatrix_inverse_coefficient_contDiffOn _ G (fun i j=>(g i j).contDiffOn) nz i j
  have ps(i:Ix3):ContDiff ℝ ∞ (p i):=
    (show V→L[ℝ]ℝ from PiLp.proj 2 (fun _:Ix3=>ℝ) i).contDiff.comp contDiff_snd
  have part(i:Ix4):ContDiffOn ℝ ∞ (fun a:T=>∑j:Ix3,Q a i j.succ*p j a) D:=
    ContDiffOn.sum (fun j _=>(q i j.succ).mul (ps j).contDiffOn)
  have sqs:ContDiffOn ℝ ∞ (fun a:T=>∑i:Ix3,∑j:Ix3,Q a i.succ j.succ*p i a*p j a) D:=
    ContDiffOn.sum (fun i _=>ContDiffOn.sum (fun j _=>
      ((q i.succ j.succ).mul (ps i).contDiffOn).mul (ps j).contDiffOn))
  have pres:ContDiffOn ℝ ∞ P D:=
    ((contDiffOn_const.sub (q 0 0)).add (contDiffOn_const.mul (part 0))).sub sqs
  exact ⟨od,pres⟩

/-- The written pressure can be compared at nearby physical events
with *the same slope*, even before deciding which chord pressures
are positive. Its inverse is differentiated only in that one true
metric room, not at the missing blowup scale. -/
theorem c30rTod5_the_original_pressure_at_any_one_bounded_slope_has_one_uniform_lipschitz_price_in_every_true_physical_event_buffer
    {I:Type*}(F:Set I)(G:I→Cov2)(U K:Set E)(Uo:IsOpen U)(KU:K⊆U)(Kv:Convex ℝ K)
    (B R d:ℝ)(B0:0≤B)(dp:0<d)
    (gs:∀a∈F,ContDiffOn ℝ ∞ (G a) U)
    (pay:∀a∈F,∀z∈K,‖G a z‖≤B ∧ (G a z).det≤ -d ∧ ‖fderiv ℝ (G a) z‖≤B):
    ∃C:NNReal,∀a∈F,∀p:V,‖p‖≤R→
      LipschitzOnWith C (fun z=>c30rTod5OwnMatrixConormalPressure (G a z,p)) K:=by
  let M:=Tod5PhysicalMatrixAndGraphSlope
  let D:Set M:={x|x.1.det<0}
  let P:=c30rTod5OwnMatrixConormalPressure
  obtain ⟨Do,Ps⟩:=tod5_original_universal_conormal_pressure_is_smooth_where_the_own_matrix_is_negative D rfl
  let K₀:Set M := (Metric.closedBall (0:Matrix Ix4 Ix4 ℝ) B ×ˢ Metric.closedBall (0:V) R)∩{x|x.1.det≤ -d}
  let L(i j:Ix4):Matrix Ix4 Ix4 ℝ→L[ℝ]ℝ:=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>ℝ) j).comp
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>Ix4→ℝ) i)
  have ds:Continuous (fun x:M=>x.1.det):=continuousOn_univ.mp
    (actualMatrix_det_contDiffOn univ Prod.fst (fun i j=>((L i j).contDiff.comp contDiff_fst).contDiffOn)).continuousOn
  have kc:IsCompact K₀:=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right (isClosed_le ds continuous_const)
  have KD:K₀⊆D:=fun x hx=>hx.2.trans_lt (neg_lt_zero.mpr dp)
  have dpc:ContinuousOn (fun x:M=>‖fderiv ℝ P x‖) K₀:=
    ((Ps.fderiv_of_isOpen Do (m:=∞) (by simp)).continuousOn.norm).mono KD
  obtain ⟨A,Ap⟩:=kc.bddAbove_image dpc
  let A₀:=max 0 A
  have An:0≤A₀:=le_max_left _ _
  let C:NNReal:=⟨A₀*B,mul_nonneg An B0⟩
  refine ⟨C,?_⟩
  intro a ha p hp
  let f:=fun z:E=>(G a z,p)
  have hit(z:E)(hz:z∈K):f z∈K₀:=by
    have b:∀z:E,z∈K→G a z∈Metric.closedBall (0:Matrix Ix4 Ix4 ℝ) B:=fun z hz=>by
      simpa only [Metric.mem_closedBall,dist_zero_right] using (pay a ha z hz).1
    have t:p∈Metric.closedBall (0:V) R:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hp
    exact ⟨⟨b z hz,t⟩,(pay a ha z hz).2.1⟩
  have h(z:E)(hz:z∈K):DifferentiableAt ℝ (P ∘ f) z ∧ ‖fderiv ℝ (P ∘ f) z‖≤A₀*B:=by
    have d:DifferentiableAt ℝ (G a) z:=((gs a ha).contDiffAt (Uo.mem_nhds (KU hz))).differentiableAt (by simp)
    let J: E→L[ℝ]M:=(fderiv ℝ (G a) z).prod 0
    have Jd:HasFDerivAt f J z:=d.hasFDerivAt.prodMk (hasFDerivAt_const (c:=p) z)
    have fd:DifferentiableAt ℝ P (f z):=(Ps.contDiffAt (Do.mem_nhds (KD (hit z hz)))).differentiableAt (by simp)
    have af:HasFDerivAt (P ∘ f) ((fderiv ℝ P (f z)).comp J) z:=fd.hasFDerivAt.comp z Jd
    have j:‖J‖≤B:=J.opNorm_le_bound B0 (fun v=>by
      change max ‖fderiv ℝ (G a) z v‖ ‖(0:V)‖≤B*‖v‖
      rw [norm_zero]
      exact max_le (((fderiv ℝ (G a) z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (pay a ha z hz).2.2 (norm_nonneg _))) (mul_nonneg B0 (norm_nonneg _)))
    have Dp:‖fderiv ℝ P (f z)‖≤A₀:= (Ap (mem_image_of_mem _ (hit z hz))).trans (le_max_right _ _)
    refine ⟨af.differentiableAt,?_⟩
    rw [af.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul Dp j (norm_nonneg _) An)
  exact Kv.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ) (fun z hz=>(h z hz).1) (fun z hz=>show ‖fderiv ℝ (P ∘ f) z‖≤A₀*B from (h z hz).2)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_pressure_at_any_one_bounded_slope_has_one_uniform_lipschitz_price_in_every_true_physical_event_buffer
