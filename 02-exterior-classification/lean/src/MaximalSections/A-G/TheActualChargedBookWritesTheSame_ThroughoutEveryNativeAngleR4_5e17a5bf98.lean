import C30RSeatEndsTheNativeChargedHorizonRoomsOfOneCountedZeroGravityEndRetainThePhysicalPositiveScreenAndTheirOriginalElectricAndMagneticReadingsInThatSameAtlasR2
import C30RTod5TheOneActualChargedGaussianAngularFamilyHasItsOwnFullSupportMeasuredAtlasAndTheSameIntrinsicDriftForEverySmoothTrial
import C30RTod5TheLiteralChargedAngularScreenSuppliesItsSmoothTrueWeightedAdjointCoefficientsAndTheExactRawTwoColumnEquationR2

namespace EMClassification.Tod4
open C30RSeatEnds WedgeEdge ClassificationInput Tod3.Recovery Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E₂" => LabelPlane
local notation "D" => SpaceTimeModel
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E₂)
local notation "∂₀" => c30rTod5EuclideanAngularDerivative

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][Nonempty Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]
local notation "E₀" => (c30rTod5ActualSmoothAngularTrialFunctions (Y:=Y))

theorem c30rTod5_the_actual_original_screen_rows_are_positive_and_smooth_on_the_whole_registered_chart
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)
    (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i))(i:Y):
    let O:=(B.B.chart i).target
    let C:=(A i).A
    let a:=c30rTod5NativeAngularWeightedPrincipal C
    let b:=c30rTod5NativeAngularWeightedLower C
    (∀z∈O,chargedGaussianAngleInjection (c30rTod5ReadSameProductAngle z)∈originalChargedGaussianWrittenRoom (A i).δ (A i).O) ∧
    (∀k l,ContDiffOn ℝ ∞ (a k l) O) ∧ (∀k,ContDiffOn ℝ ∞ (b k) O) ∧
    (∀k l z,a k l z=a l k z) ∧
    ∀ z∈O,∀v:Fin 2→ℝ,0≤∑k,∑l,a k l z*v k*v l := by
  classical
  intro O C a b
  let r:=A i
  let K:=c30rTod5ReadSameProductAngle
  let L:=chargedGaussianAngleInjection
  have inc(z:E₂)(Z:z∈O):L (K z)∈originalChargedGaussianWrittenRoom r.δ r.O:=by
    have eq:actualSingleNullCollarRead (L (K z))=(0,0,K z):=by
      ext <;> simp [L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
    rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,eq]
    have dp:=r.positive.1.trans_le r.width
    exact ⟨⟨neg_lt_zero.mpr dp,dp⟩,mem_univ _,r.ball (Metric.ball_subset_closedBall ((B.target i z).1 Z))⟩
  obtain ⟨as,bs,ab,pp⟩:=c30rTod5_the_original_screen_density_matrix_and_drift_coefficients_are_smooth_and_strictly_elliptic_in_their_actual_room
    C O (fun z Z=>inc z Z) (fun z Z=>((owns i).2.2.2.2.2 _ (inc z Z)).1)
  refine ⟨inc,as,bs,ab,?_⟩
  intro z Z v
  by_cases h:v=0
  · subst v
    simp
  · exact (pp z Z v h).le

theorem c30rTod5_the_differential_of_the_measured_charged_chart_writes_its_actual_intrinsic_current_as_the_same_weighted_rows
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)
    (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i))(i:Y)(u:E₀):
    let e:=B.B.chart i
    let a:=c30rTod5NativeAngularWeightedPrincipal (A i).A
    let b:=c30rTod5NativeAngularWeightedLower (A i).A
    let g:=u.val∘e.symm
    let J:=fun (k:Fin 2)(z:E₂)=>(∑l:Fin 2,a k l z*∂₀ l g z)+b k z*g z
    (∀l,ContDiffOn ℝ ∞ (J l) e.target) ∧
      ∀x∈e.source,(∑l:Fin 2,J l (e x) • knActualAngularAxis l)=
        B.B.realDensity i (e x) • (mfderiv I₂ IE e x) (B.current u x) := by
  classical
  intro e a b g J
  let r:=A i
  let q:=chartAt Ω i
  let K:=c30rTod5ReadSameProductAngle
  let F:=c30rTod5WriteSameProductAngle
  obtain ⟨room,as,bs,ab,pp⟩:=c30rTod5_the_actual_original_screen_rows_are_positive_and_smooth_on_the_whole_registered_chart A B owns i
  have gs:ContDiffOn ℝ ∞ g e.target:=by
    intro z Z
    exact (contMDiffAt_iff_contDiffAt.mp ((u.property _).comp z
      ((B.inverse i).contMDiffAt (e.open_target.mem_nhds Z)))).contDiffWithinAt
  have js(k:Fin 2):ContDiffOn ℝ ∞ (J k) e.target:=by
    intro z Z
    have gz:=gs.contDiffAt (e.open_target.mem_nhds Z)
    refine ((ContDiffAt.sum fun l _=>((as k l).contDiffAt (e.open_target.mem_nhds Z)).mul ?_).add
      (((bs k).contDiffAt (e.open_target.mem_nhds Z)).mul gz)).contDiffWithinAt
    exact ((gz.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)
  refine ⟨js,?_⟩
  intro x X
  let z:=e x
  let y:=q x
  have Z:z∈e.target:=e.map_source X
  have inv(w:E₂):e.symm w=q.symm (K w):=by
    change (B.B.chart i).symm w=_
    rw [B.chart i]
    rfl
  have ef:(e:Y→E₂)=F∘q:=by
    funext z
    change B.B.chart i z=_
    rw [B.chart i]
    rfl
  have rz:z=F y:=congrFun ef x
  have yz:K z=y:=by rw [rz,c30rTod5_read_write_same_product_angle]
  have yp:y∈Metric.ball (q i) r.d:=yz ▸ (B.target i z).1 Z
  have qx:x∈q.source:=by
    change x∈(B.B.chart i).source at X
    rw [B.chart i] at X
    exact X.1.1
  let V:=chargedNativePhysicalDriftVector r.A (u.val∘q.symm) y
  have Vread:(mfderiv I₂ I₂ q x) (B.current u x)=V:=B.currentRead u i x qx yp
  have qw:MDifferentiableAt I₂ I₂ q x:=
    ((contMDiffOn_chart (I:=I₂) (n:=∞) (x:=i)).contMDiffAt (q.open_source.mem_nhds qx)).mdifferentiableAt (by simp)
  have dE:(mfderiv I₂ IE e x) (B.current u x)=F V:=by
    have hf:MDifferentiableAt I₂ IE F (q x):=
      (show ContMDiff I₂ IE ∞ F from F.contDiff.contMDiff).mdifferentiableAt (by simp)
    have formula:mfderiv I₂ IE e x=(mfderiv I₂ IE F (q x)).comp (mfderiv I₂ I₂ q x):=by
      rw [ef]
      exact mfderiv_comp x hf qw
    have eval:=DFunLike.congr_fun formula (B.current u x)
    calc
      _=(mfderiv I₂ IE F (q x)) ((mfderiv I₂ I₂ q x) (B.current u x)):=eval
      _=_:=by rw [Vread,mfderiv_eq_fderiv,F.fderiv];rfl
  have ug:(u.val∘q.symm)=g∘F:=by
    funext t
    change u.val (q.symm t)=u.val (e.symm (F t))
    rw [inv,c30rTod5_read_write_same_product_angle]
  have P(k:Fin 2):J k z=B.B.realDensity i z * (F V) k:=by
    let p: E₂→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Fin 2=>ℝ) k
    have p' (l:Fin 2):∂₀ l p z=if l=k then 1 else 0:=by
      change fderiv ℝ p z (knActualAngularAxis l)=_
      rw [p.fderiv]
      by_cases eq:l=k
      · subst l
        simp [p,knActualAngularAxis]
      · have eq' : k≠l := Ne.symm eq
        simp [p,knActualAngularAxis,eq,eq']
    have t:=c30rTod5_the_native_weighted_angular_adjoint_coefficients_pay_the_actual_raw_covector_pair
      r.A z (room z Z) g p ((gs.contDiffAt (e.open_target.mem_nhds Z)).differentiableAt (by simp)) p.differentiableAt
    change c30rTod5NativeAngularScreenRho r.A z*c30rTod5OriginalChargedJetFirstOrderPair r.A (g∘F) (p∘F) (K z)=
      (∑l:Fin 2,∑j:Fin 2,∂₀ l g z*(a l j z*∂₀ j p z))+∑l:Fin 2,∂₀ l p z*(b l z*g z) at t
    have simpR:(∑l:Fin 2,∑j:Fin 2,∂₀ l g z*(a l j z*∂₀ j p z))+∑l:Fin 2,∂₀ l p z*(b l z*g z)=J k z:=by
      simp_rw [p']
      have s₁(l:Fin 2): (∑j:Fin 2,∂₀ l g z*(a l j z*(if j=k then 1 else 0)))=∂₀ l g z*a l k z:=by
        calc
          _=(∑j:Fin 2,if j=k then ∂₀ l g z*a l j z else 0):=by
            apply Finset.sum_congr rfl
            intro j _
            by_cases h:j=k <;> simp only [h,if_true,if_false,mul_zero,mul_one]
          _=_:=by simp [Finset.sum_ite_eq']
      have s₂: (∑l:Fin 2,(if l=k then 1 else 0)*(b l z*g z))=b k z*g z:=by
        calc
          _=(∑l:Fin 2,if l=k then b l z*g z else 0):=by
            apply Finset.sum_congr rfl
            intro l _
            by_cases h:l=k <;> simp only [h,if_true,if_false,zero_mul,one_mul]
          _=_:=by simp [Finset.sum_ite_eq']
      rw [s₂]
      simp_rw [s₁]
      change _=(∑l:Fin 2,a k l z*∂₀ l g z)+b k z*g z
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [show a l k z=a k l z from ab l k z,mul_comm]
    rw [simpR,yz,←ug] at t
    have LL:c30rTod5OriginalChargedJetFirstOrderPair r.A (u.val∘q.symm) (p∘F) y=(F V) k:=by
      change fderiv ℝ (⇑(p.comp F)) y V=(F V) k
      rw [(p.comp F).fderiv]
      rfl
    have ρ:B.B.realDensity i z=c30rTod5NativeAngularScreenRho r.A z:=(B.density i z Z).1
    rw [LL,←ρ] at t
    exact t.symm
  rw [dE]
  ext k
  change ((∑l:Fin 2,J l z • knActualAngularAxis l) :E₂) k=(B.B.realDensity i z • F V :E₂) k
  rw [show ((∑l:Fin 2,J l z • knActualAngularAxis l):E₂) k=J k z by
    let p:E₂→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Fin 2=>ℝ) k
    change p (∑l:Fin 2,J l z • knActualAngularAxis l)=_
    rw [map_sum]
    rw [Fin.sum_univ_two]
    fin_cases k <;> simp [p,knActualAngularAxis,PiLp.smul_apply]]
  exact P k

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_original_screen_rows_are_positive_and_smooth_on_the_whole_registered_chart
#print axioms EMClassification.Tod4.c30rTod5_the_differential_of_the_measured_charged_chart_writes_its_actual_intrinsic_current_as_the_same_weighted_rows