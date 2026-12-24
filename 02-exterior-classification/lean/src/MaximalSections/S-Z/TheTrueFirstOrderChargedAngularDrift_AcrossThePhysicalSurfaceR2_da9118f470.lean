import C30RSeatEndsTheActualCountedDegenerateHorizonDeterminesASingleRaisedPhysicalEinsteinMaxwellFluxInAllNativeAngularRoomsFromItsOneWeightedDensityR2
import C30RTod5TheActualTwoDimensionalPositiveScreenPaysItsSmoothOriginalWeakEnergyFactorAndLiteralWeightedDriftPairing

namespace EMClassification.Tod4
open C30RSeatEnds WedgeEdge Set Function Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "D" => SpaceTimeModel

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {Y:Type*} [TopologicalSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]

def c30rTod5TruePairColumns (g:Ω→ℝ)(z:Ω):Ω:=
  (fderiv ℝ g z (1,0),fderiv ℝ g z (0,1))

def c30rTod5OriginalChargedJetFirstOrderPair {O:Set D}
    (A:ActualSmoothNHWrittenData O)(u v:Ω→ℝ)(z:Ω):ℝ:=
  fderiv ℝ v z (chargedNativePhysicalDriftVector A u z)

theorem c30rTod5_the_actual_raised_charged_drift_pairs_with_the_test_by_its_two_original_dual_metric_columns
    {O:Set D}(A:ActualSmoothNHWrittenData O)(u v:Ω→ℝ)(z:Ω)
    (dp:gncScreenDet (A.a (chargedGaussianAngleInjection z)) (A.b (chargedGaussianAngleInjection z))
      (A.c (chargedGaussianAngleInjection z))≠0) :
    let q:=chargedGaussianAngleInjection z
    let d:=gncScreenDet (A.a q) (A.b q) (A.c q)
    let a:=A.c q/d
    let b:=-A.b q/d
    let c:=A.a q/d
    let h:Ω:=(A.h₁ q,A.h₂ q)
    c30rTod5OriginalChargedJetFirstOrderPair A u v z=
      c30rTod5ActualScreenDualPair a b c (c30rTod5TruePairColumns u z) (c30rTod5TruePairColumns v z)+
      c30rTod5ActualScreenDualPair a b c (u z • h) (c30rTod5TruePairColumns v z) := by
  intro q d a b c h
  let p:=chargedNativePhysicalDriftVector A u z
  have pE:p=p.1 • ((1,0):Ω)+p.2 • ((0,1):Ω):=by apply Prod.ext <;> simp
  have id (K:Ω→L[ℝ]ℝ):K p=p.1*K (1,0)+p.2*K (0,1):=by
    calc
      K p=K (p.1 • ((1,0):Ω)+p.2 • ((0,1):Ω)):=congrArg K pE
      _=_:=by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change fderiv ℝ v z p=_
  rw [id (fderiv ℝ v z)]

  let η:=chargedNativePhysicalDriftOneForm A u z
  have h₁:η (1,0)=fderiv ℝ u z (1,0)+u z*A.h₁ q:=by
    change fderiv ℝ u z (1,0)+u z*(A.h₁ q*1+A.h₂ q*0)=_
    ring
  have h₂:η (0,1)=fderiv ℝ u z (0,1)+u z*A.h₂ q:=by
    change fderiv ℝ u z (0,1)+u z*(A.h₁ q*0+A.h₂ q*1)=_
    ring
  change ((A.c q*(η (1,0))-A.b q*(η (0,1)))/d)*(fderiv ℝ v z (1,0))+
    ((A.a q*(η (0,1))-A.b q*(η (1,0)))/d)*(fderiv ℝ v z (0,1))=_
  rw [h₁,h₂]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,c30rTod5ActualScreenDualPair,c30rTod5TruePairColumns,a,b,c,h]
  field_simp [show d≠0 from dp] <;> ring

/-- This consumes the one true raised angular drift. Boundedness and
continuity are obtained on the compact original angle, not from finite
projections or from independent test charts. -/
theorem c30rTod5_one_intrinsic_first_order_angular_drift_has_the_same_continuous_actual_test_pairing_in_every_native_room
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (u v:Y→ℝ)(us:ContMDiff I₂ RModel ∞ u)(vs:ContMDiff I₂ RModel ∞ v)
    (X:∀x:Y,TangentSpace I₂ x)
    (reads:∀i x,x∈(chartAt Ω i).source→(chartAt Ω i) x∈Metric.ball (chartAt Ω i i) (A i).d→
      mfderiv I₂ I₂ (chartAt Ω i) x (X x)=chargedNativePhysicalDriftVector (A i).A (u∘(chartAt Ω i).symm) ((chartAt Ω i) x)) :
    let W:=fun x:Y=>(show ℝ from mfderiv I₂ RModel v x (X x))
    Continuous W ∧
      ∀i x,x∈(chartAt Ω i).source→(chartAt Ω i) x∈Metric.ball (chartAt Ω i i) (A i).d→
        W x=c30rTod5OriginalChargedJetFirstOrderPair (A i).A (u∘(chartAt Ω i).symm) (v∘(chartAt Ω i).symm) ((chartAt Ω i) x) := by
  intro W
  have rwW(i x:Y)(src:x∈(chartAt Ω i).source)(ball:(chartAt Ω i) x∈Metric.ball (chartAt Ω i i) (A i).d):
      W x=c30rTod5OriginalChargedJetFirstOrderPair (A i).A (u∘(chartAt Ω i).symm) (v∘(chartAt Ω i).symm) ((chartAt Ω i) x) :=by
    let e:=chartAt Ω i
    let p:=v∘e.symm
    have ed:=((contMDiffOn_chart (I:=I₂) (n:=∞) (x:=i)).contMDiffAt (e.open_source.mem_nhds src)).mdifferentiableAt (by simp)
    have bd:=((contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=i)).contMDiffAt (e.open_target.mem_nhds (e.map_source src))).mdifferentiableAt (by simp)
    have pd:MDifferentiableAt I₂ RModel p (e x):=(vs _).mdifferentiableAt (by simp) |>.comp _ bd
    have near:p∘e=ᶠ[𝓝 x]v:=(e.open_source.eventually_mem src).mono (fun y hy=>congrArg v (e.left_inv hy))
    have eq:=DFunLike.congr_fun (near.mfderiv_eq (I:=I₂) (I':=RModel)) (X x)
    rw [mfderiv_comp x pd ed,mfderiv_eq_fderiv] at eq
    change (fderiv ℝ p (e x)) (mfderiv I₂ I₂ e x (X x))=W x at eq
    have R:mfderiv I₂ I₂ e x (X x)=chargedNativePhysicalDriftVector (A i).A (u∘e.symm) (e x):=
      reads i x src ball
    rw [R] at eq
    exact eq.symm
  refine ⟨?_,rwW⟩
  rw [continuous_iff_continuousAt]
  intro i
  let c:=chartAt Ω i
  let y:=c i
  let g:=u∘c.symm
  let p:=v∘c.symm
  have s:i∈c.source:=mem_chart_source _ _
  have hit:y∈Metric.ball y (A i).d:=Metric.mem_ball_self (A i).positive.2
  have pos:y∈c.target:=c.map_source s
  have inv:=((contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=i)).contMDiffAt (c.open_target.mem_nhds pos))
  have gs:ContDiffAt ℝ ∞ g y:=contMDiffAt_iff_contDiffAt.mp ((us _).comp _ inv)
  have ps:ContDiffAt ℝ ∞ p y:=contMDiffAt_iff_contDiffAt.mp ((vs _).comp _ inv)
  have ws:ContDiffAt ℝ ∞ (chargedNativePhysicalDriftVector (A i).A g) y:=
    (the_actual_drift_norm_and_electric_read_of_one_charged_native_angular_cell_are_smooth_in_that_same_cell (A i) g y gs hit).2.1
  have pairP:ContinuousAt (c30rTod5OriginalChargedJetFirstOrderPair (A i).A g p) y:=
    ((ps.fderiv_right (m:=∞) (by simp)).clm_apply ws).continuousAt
  have cs:ContinuousAt c i:=c.continuousOn.continuousAt (c.open_source.mem_nhds s)
  apply (pairP.comp cs).congr
  filter_upwards [c.open_source.eventually_mem s,cs (Metric.isOpen_ball.eventually_mem hit)] with x X Y'
  exact (rwW i x X Y').symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_raised_charged_drift_pairs_with_the_test_by_its_two_original_dual_metric_columns
#print axioms EMClassification.Tod4.c30rTod5_one_intrinsic_first_order_angular_drift_has_the_same_continuous_actual_test_pairing_in_every_native_room