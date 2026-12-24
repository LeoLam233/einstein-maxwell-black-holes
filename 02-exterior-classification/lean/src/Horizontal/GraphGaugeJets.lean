import C30RSeatHorizontalGraphGaugeChart
import C30RSeatHorizontalRankJets
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}


theorem c30rGenuineBoxHasStationaryPrimitive {q:H.outside} (W:ActualAffinePhysicalBox H q) (Q:ActualNormalizedErnstPotentials H)
    (A:ActualBoxActionFamily W Q.a Q.b Q.ψ) (s:ℝ):
    ∃w,W.c30rPrimitive Q s w ∧ ∀i,translationInvariantOn (eAxis 0) (fun z=>w z i) W.dom := by
  let w:=fun x=>A.primitive.parameter x s
  refine ⟨w,⟨fun i=>(contDiffOn_const.mul (A.primitive.zeroSmooth i)).add (contDiffOn_const.mul (A.primitive.halfSmooth i)),?_,fun x hx=>A.primitive.curl x hx s⟩,A.primitive.stationary s⟩
  intro x hx
  calc
    _=1-(registeredAngleDenPoly (W.c30rU Q)).eval x s:=A.primitive.normal x hx s
    _=_:=by rw [actual_registered_den_poly_eval,W.c30rPhysicalChi_read Q s x hx];rfl

theorem c30rTimeAffineClockColumn (F:SpaceTimeModel→SpaceTimeModel)
    (time:∀ (x:SpaceTimeModel) (t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (x:SpaceTimeModel) (dx:DifferentiableAt ℝ F x):fderiv ℝ F x (eAxis 0)=eAxis 0 := by
  let line:=fun t:ℝ=>x+t • eAxis 0
  have pd:HasDerivAt line (eAxis 0) 0:=by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (eAxis 0)).const_add x
  have pd':HasDerivAt (fun t:ℝ=>F x+t • eAxis 0) (eAxis 0) 0:=by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (eAxis 0)).const_add (F x)
  have x0:line 0=x:=by simp [line]
  have now:HasFDerivAt F (fderiv ℝ F x) (line 0):=x0.symm ▸ dx.hasFDerivAt
  exact (now.comp_hasDerivAt 0 pd).unique (pd'.congr_of_eventuallyEq (Eventually.of_forall (time x)))

theorem c30rChartPullOneIsDifferentiable (F:SpaceTimeModel→SpaceTimeModel) (w₀:SpaceTimeModel→V4)
    (x:SpaceTimeModel) (sm:ContDiffAt ℝ 2 F x) (vs:∀i,DifferentiableAt ℝ (fun y=>w₀ y i) (F x)) (i:Ix4):
    DifferentiableAt ℝ (fun y=>c30rReadOne F w₀ y i) x := by
  have first:=sm.differentiableAt (by norm_num)
  have dd:DifferentiableAt ℝ (fderiv ℝ F) x:=(sm.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have A (k:Ix4):DifferentiableAt ℝ (fun y=>axisRead k (fderiv ℝ F y (eAxis i))) x:=
    (axisRead k).differentiableAt.comp x (dd.clm_apply (differentiableAt_const (eAxis i)))
  change DifferentiableAt ℝ (fun y=>c30rGaugeOne (w₀ (F y)) (fderiv ℝ F y (eAxis i))) x
  simp only [c30rGaugeOne,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  apply DifferentiableAt.fun_sum;intro j hj
  exact ((vs j).comp x first).mul (A j)

theorem c30rPhysicalSourceGaugeSuppliesItsOwnJets (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (z:SpaceTimeModel) {q:H.outside} (W:ActualAffinePhysicalBox H q) (w₀:SpaceTimeModel→V4)
    (good:W.c30rPrimitive Q s w₀) (st:∀i,translationInvariantOn (eAxis 0) (fun x=>w₀ x i) W.dom)
    (F:SpaceTimeModel→SpaceTimeModel) (fs:ContDiffAt ℝ ∞ F z)
    (time:∀ (x:SpaceTimeModel) (t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (phys:∀ᶠ x in 𝓝 z,F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x):
    let v:=c30rReadOne F w₀
    (∀ᶠ x in 𝓝 z,v x 0=1-c30rOriginalActiveD D Q p s x) ∧
    (∀i,DifferentiableAt ℝ (fun y=>v y i) z) ∧ ∀ᶠ t:ℝ in 𝓝 0,v (normChartLine z (eAxis 0) t)=v z := by
  intro v
  have dz:=fs.differentiableAt (by simp : (∞:ℕ∞ω)≠0)
  have f2:ContDiffAt ℝ 2 F z:=fs.of_le (by norm_num)
  have nb:∀ᶠ x in 𝓝 z,DifferentiableAt ℝ F x:=(f2.eventually (by norm_num)).mono (fun _ a=>a.differentiableAt (by norm_num))
  have center:=phys.self_of_nhds
  refine ⟨?_,fun i=>c30rChartPullOneIsDifferentiable F w₀ z f2 (fun k=>((good.1 k _ center.1).contDiffAt (W.dom_open.mem_nhds center.1)).differentiableAt (by simp)) i,?_⟩
  · filter_upwards [phys,nb] with x h dx
    change c30rGaugeOne (w₀ (F x)) (fderiv ℝ F x (eAxis 0))=1-actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p x)
    rw [c30rTimeAffineClockColumn F time x dx,c30rGaugeOne_axis,←h.2];exact good.2.1 _ h.1
  · have line:HasDerivAt (fun t:ℝ=>z+t • eAxis 0) (eAxis 0) 0:=by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (eAxis 0)).const_add z
    have mov:Tendsto (fun t:ℝ=>z+t • eAxis 0) (𝓝 0) (𝓝 z):=by simpa only [zero_smul,add_zero] using line.continuousAt.tendsto
    filter_upwards [mov.eventually phys,mov.eventually nb] with t h df
    have jet:=c30rTimeAffineJet F time z t dz df
    have imag:F z+t • eAxis 0∈W.dom:=time z t ▸ h.1
    have slot:w₀ (F (z+t • eAxis 0))=w₀ (F z):=by
      rw [time];ext i;exact st i t _ center.1 imag
    funext i
    change c30rGaugeOne (w₀ (F (z+t • eAxis 0))) (fderiv ℝ F (z+t • eAxis 0) (eAxis i))=c30rGaugeOne (w₀ (F z)) (fderiv ℝ F z (eAxis i))
    rw [slot,jet]

#print axioms c30rPhysicalSourceGaugeSuppliesItsOwnJets
end
end EMClassification.Tod4

