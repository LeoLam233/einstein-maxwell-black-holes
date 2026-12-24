import C30RTod5TheActualChargedTrialBookRetainsItsLiteralPhysicalScreenGramAndTheDualEquationOfItsOwnCurrentR2
import C30RSeatEndsProductAngleArea

namespace EMClassification.Tod4
open C30RSeatEnds WedgeEdge ClassificationInput Tod3.Recovery Set Function Filter Topology MeasureTheory Matrix
open scoped Topology Manifold ContDiff BigOperators ENNReal Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E₂" => LabelPlane
local notation "D" => SpaceTimeModel
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "IE" => 𝓘(ℝ,E₂)

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][Nonempty Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]

/-- Reuses the full Gram stored in the same original trial book. Area
preservation is a consequence of the physical angular isometry and not
a second measure assigned to the clock action. -/
theorem c30rTod5_the_actual_charged_screen_isometry_preserves_the_same_measured_trial_books_original_physical_area
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)
    (metric:∀i z,B.B.metric i z=actualNHScreenCov (A i).A.a (A i).A.b (A i).A.c
        (chargedGaussianAngleInjection (c30rTod5ReadSameProductAngle z)))
    (P:Y≃ₜY)(ps:ContMDiff I₂ I₂ ∞ P)
    (iso:∀x (u v:TangentSpace I₂ x),
      c30rTod5ChargedIntrinsicScreenGram A (P x) (mfderiv I₂ I₂ P x u) (mfderiv I₂ I₂ P x v)=
      c30rTod5ChargedIntrinsicScreenGram A x u v):
    B.B.Isometry P ∧ MeasurePreserving P B.μ B.μ := by
  classical
  let e:=B.B.chart
  let q:Y→OpenPartialHomeomorph Y Ω:=chartAt Ω
  let F:=c30rTod5WriteSameProductAngle
  let K:=c30rTod5ReadSameProductAngle
  let G(i:Y)(z:E₂):=B.B.metric i z
  have rinv(i:Y)(z:E₂):(e i).symm z=(q i).symm (K z):=by
    change (B.B.chart i).symm z=_
    rw [B.chart i]
    rfl
  have targetOld(i:Y)(z:E₂)(Z:z∈(e i).target):K z∈(q i).target:=
    (A i).sub ((A i).ball (Metric.ball_subset_closedBall ((B.target i z).1 Z)))
  have qx(i:Y)(z:E₂)(Z:z∈(e i).target):(e i).symm z∈(q i).source:=by
    rw [rinv]
    exact (q i).map_target (targetOld i z Z)
  have yx(i:Y)(z:E₂)(Z:z∈(e i).target):q i ((e i).symm z)=K z:=by
    rw [rinv,(q i).right_inv (targetOld i z Z)]
  have rb(i:Y)(z:E₂)(Z:z∈(e i).target):ContMDiffAt IE I₂ ∞ (e i).symm z:=
    (B.inverse i).contMDiffAt ((e i).open_target.mem_nhds Z)
  have d(i:Y)(z:E₂)(Z:z∈(e i).target)(v:E₂):
      mfderiv I₂ I₂ (q i) ((e i).symm z) (mfderiv IE I₂ (e i).symm z v)=K v:=by
    have ec:=((contMDiffOn_chart (I:=I₂) (n:=∞) (x:=i)).contMDiffAt
      ((q i).open_source.mem_nhds (qx i z Z))).mdifferentiableAt (by simp)
    have h:=mfderiv_comp_apply (I:=IE) (I':=I₂) (I'':=I₂) z ec ((rb i z Z).mdifferentiableAt (by simp)) v
    have near:(q i)∘(e i).symm=ᶠ[𝓝 z]K:=((e i).open_target.eventually_mem Z).mono (fun y Y=>yx i y Y)
    rw [near.mfderiv_eq (I:=IE) (I':=I₂),mfderiv_eq_fderiv,K.fderiv] at h
    exact h.symm
  have pair(i:Y)(z:E₂)(Z:z∈(e i).target)(u v:E₂):
      c30rTod5ChargedIntrinsicScreenGram A ((e i).symm z) (mfderiv IE I₂ (e i).symm z u) (mfderiv IE I₂ (e i).symm z v)=
      chargedTrueScreenG (A i).A (chargedGaussianAngleInjection (K z)) (K u) (K v) := by
    rw [c30rTod5_the_two_original_charged_intrinsic_gram_spellings_are_identical,
      every_genuine_Gaussian_horizon_angle_chart_reads_the_same_physical_tangent_Gram_with_its_own_actual_manifold_derivative
        A i ((e i).symm z) (qx i z Z) (by rw [yx i z Z]; exact (B.target i z).1 Z),
      originalChargedAngularGram_apply,d i z Z u,d i z Z v,yx i z Z]
  have basis(k:Fin 2):K (labelAxis k)=(if k=0 then ((1,0):Ω) else (0,1)):=by fin_cases k <;> rfl
  have read(i:Y)(z:E₂):G i z=spherePairMatrix (originalChargedAngularGram (A i).A (chargedGaussianAngleInjection (K z))) K:=by
    change B.B.metric i z=_
    rw [metric]
    ext u v
    change _=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection (K z)) (K (labelAxis u)) (K (labelAxis v))
    rw [originalChargedAngularGram_apply,basis,basis]
    fin_cases u <;> fin_cases v <;> simp [actualNHScreenCov,chargedTrueScreenG,K]
  have ge:B.B.Isometry P:=by
    intro i k z Z U
    let x:=(e i).symm z
    let τ:E₂→E₂:=(e k)∘P∘(e i).symm
    have tx:P x∈(e k).source:=U
    have tZ:τ z∈(e k).target:=(e k).map_source tx
    have fw:ContMDiffAt I₂ IE ∞ (e k) (P x):=(B.forward k).contMDiffAt ((e k).open_source.mem_nhds tx)
    have PR:ContMDiffAt IE I₂ ∞ (P∘(e i).symm) z:=ps.contMDiffAt.comp z (rb i z Z)
    have tr:ContMDiffAt IE IE ∞ τ z:=fw.comp z PR
    have rz:(e k).symm (τ z)=P x:=(e k).left_inv tx
    have eq:(e k).symm∘τ=ᶠ[𝓝 z]P∘(e i).symm:=by
      have room:∀ᶠ y in 𝓝 z,P ((e i).symm y)∈(e k).source:=
        PR.continuousAt.preimage_mem_nhds ((e k).open_source.mem_nhds tx)
      filter_upwards [room] with y T
      exact (e k).left_inv T
    have diff(w:E₂):
        (show Ω from mfderiv IE I₂ (e k).symm (τ z) (fderiv ℝ τ z w))=
        (show Ω from mfderiv I₂ I₂ P x (mfderiv IE I₂ (e i).symm z w)):=by
      have a:=mfderiv_comp_apply z ((rb k _ tZ).mdifferentiableAt (by simp)) (tr.mdifferentiableAt (by simp)) w
      rw [eq.mfderiv_eq (I:=IE) (I':=I₂),mfderiv_eq_fderiv] at a
      have b:=mfderiv_comp_apply z (ps.mdifferentiableAt (by simp)) ((rb i z Z).mdifferentiableAt (by simp)) w
      exact a.symm.trans b
    refine ⟨tr.contDiffAt.differentiableAt (by simp),?_⟩
    change G i z=(sphereTransitionMatrix (fderiv ℝ τ z)).transpose*G k (τ z)*sphereTransitionMatrix (fderiv ℝ τ z)
    rw [read,read,←spherePairMatrix_comp]
    ext u v
    change originalChargedAngularGram (A i).A (chargedGaussianAngleInjection (K z)) (K (labelAxis u)) (K (labelAxis v))=
      originalChargedAngularGram (A k).A (chargedGaussianAngleInjection (K (τ z))) (K (fderiv ℝ τ z (labelAxis u))) (K (fderiv ℝ τ z (labelAxis v)))
    rw [originalChargedAngularGram_apply,originalChargedAngularGram_apply,←pair i z Z,←pair k (τ z) tZ]
    have raw:=iso x (mfderiv IE I₂ (e i).symm z (labelAxis u)) (mfderiv IE I₂ (e i).symm z (labelAxis v))
    have left:((c30rTod5ChargedIntrinsicScreenGram A ((e k).symm (τ z)))
        (mfderiv IE I₂ (e k).symm (τ z) (fderiv ℝ τ z (labelAxis u))))
        (mfderiv IE I₂ (e k).symm (τ z) (fderiv ℝ τ z (labelAxis v)))=
      ((c30rTod5ChargedIntrinsicScreenGram A (P x))
        (mfderiv I₂ I₂ P x (mfderiv IE I₂ (e i).symm z (labelAxis u))))
        (mfderiv I₂ I₂ P x (mfderiv IE I₂ (e i).symm z (labelAxis v))) := by
      let Gram:=fun (y:Y)(w₁ w₂:Ω)=>c30rTod5ChargedIntrinsicScreenGram A y w₁ w₂
      change Gram ((e k).symm (τ z)) _ _=Gram (P x) _ _
      exact Eq.trans (congrArg (fun y=>Gram y _ _) rz)
        (Eq.trans (congrArg (fun a=>Gram (P x) a _) (diff (labelAxis u)))
          (congrArg (fun b=>Gram (P x) _ b) (diff (labelAxis v))))
    exact raw.symm.trans left.symm
  exact ⟨ge,B.B.same_actual_label_area_measurePreserving B.μ B.area P ge⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_charged_screen_isometry_preserves_the_same_measured_trial_books_original_physical_area