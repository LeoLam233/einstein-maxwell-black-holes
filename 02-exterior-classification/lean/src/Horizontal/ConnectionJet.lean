import C30RSeatHorizontalAmbientShape
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



private theorem c30rSMulAt {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f:SpaceTimeModel→ℝ} {k:ℕ∞ω} {x:SpaceTimeModel} (g:ContDiffAt ℝ k f x) (u:V):ContDiffAt ℝ k (fun y=>f y • u) x :=
  g.smul contDiffAt_const

theorem c30rInvMatrixJet (A:Cov2) (x:SpaceTimeModel) (k:ℕ) (h:ContDiffAt ℝ k A x) (det:(A x).det≠0) (i j:Ix4):
    ContDiffAt ℝ k (fun y=>(A y)⁻¹ i j) x := by
  let U:Set R4:={m|m.det≠0}
  have co(a b:Ix4):ContDiff ℝ ∞ (fun m:R4=>m a b):=by fun_prop
  have dc:Continuous (fun m:R4=>m.det):=
    (contDiffOn_univ.mp (actualMatrix_det_contDiffOn univ id (fun a b=>(co a b).contDiffOn))).continuous
  have uh:U∈𝓝 (A x):=(isOpen_ne_fun dc continuous_const).mem_nhds det
  have iv:ContDiffAt ℝ ∞ (fun m:R4=>m⁻¹ i j) (A x):=
    (actualMatrix_inverse_coefficient_contDiffOn U id (fun a b=>(co a b).contDiffOn) (fun _ t=>t) i j).contDiffAt uh
  exact (iv.of_le (by simp)).comp x h

theorem c30rWrittenMetricC2CreatesItsConnection (G:Cov2) (x:SpaceTimeModel) (h:ContDiffAt ℝ 2 G x)
    (det:(G x).det≠0) (sym:∀y,(G y).transpose=G y):MetricConnectionAt G x := by
  have coeff(i j:Ix4):ContDiffAt ℝ 2 (fun y=>G y i j) x:=contDiffAt_pi.mp (contDiffAt_pi.mp h i) j
  have B(k:ℕ∞ω)(y:SpaceTimeModel)(g:ContDiffAt ℝ k G y):ContDiffAt ℝ k (chartB G) y:=by
    unfold chartB;exact ContDiffAt.sum (fun i _=>ContDiffAt.sum (fun j _=>c30rSMulAt (contDiffAt_pi.mp (contDiffAt_pi.mp g i) j) _))
  have pd(i j a:Ix4):ContDiffAt ℝ 1 (fun y=>chartPartial (fun t=>G t i j) y a) x:=
    ((coeff i j).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  have iv(i j:Ix4):ContDiffAt ℝ 1 (fun y=>(G y)⁻¹ i j) x:=c30rInvMatrixJet G x 1 (h.of_le (by norm_num)) det i j
  have Γ(a i j:Ix4):ContDiffAt ℝ 1 (fun y=>christoffel G y a i j) x:=by
    unfold christoffel
    apply ContDiffAt.div _ contDiffAt_const (by norm_num)
    exact ContDiffAt.sum (fun k _=>(iv a k).mul (((pd k j i).add (pd k i j)).sub (pd i j k)))
  have gs:ContDiffAt ℝ 1 (chartGamma G) x:=by
    unfold chartGamma;exact ContDiffAt.sum (fun a _=>ContDiffAt.sum (fun i _=>ContDiffAt.sum (fun j _=>c30rSMulAt (Γ a i j) _)))
  have st(y:SpaceTimeModel)(i j:Ix4):G y i j=G y j i:=congrArg (fun m:R4=>m j i) (sym y)
  have near:∀ᶠ y in 𝓝 x,ContDiffAt ℝ 1 G y:=(h.of_le (m:=1) (by norm_num)).eventually (by norm_num)
  have dc:Continuous (fun m:R4=>m.det):=
    (contDiffOn_univ.mp (actualMatrix_det_contDiffOn univ id (fun i j=>((by fun_prop:ContDiff ℝ ∞ (fun m:R4=>m i j))).contDiffOn))).continuous
  have dn:∀ᶠ y in 𝓝 x,(G y).det≠0:=(dc.continuousAt.comp h.continuousAt).eventually_ne det
  refine ⟨B 2 x h,gs.differentiableAt (by norm_num),c30rJetMetricPairSym G x (sym x),?_,?_⟩
  · intro u v;apply chartGamma_symm;intro i j k
    rw [show (fun y=>G y i j)=(fun y=>G y j i) from funext (fun y=>st y i j)]
  · filter_upwards [near,dn] with y g d;intro a u v
    have J:MetricJetAt G y:=fun i j=>(contDiffAt_pi.mp (contDiffAt_pi.mp g i) j).differentiableAt (by norm_num)
    rw [chart_metric_diff_eq J ((B 1 y g).differentiableAt (by norm_num))]
    exact chartGamma_compatible d st (c30rJetMetricPairSym G y (sym y)) a u v

theorem c30rC3MetricGivesWholeConnectionGerm (G:Cov2) (x:SpaceTimeModel) (h:ContDiffAt ℝ 3 G x)
    (det:(G x).det≠0) (sym:∀y,(G y).transpose=G y):∀ᶠ y in 𝓝 x,MetricConnectionAt G y := by
  have dc:Continuous (fun m:R4=>m.det):=
    (contDiffOn_univ.mp (actualMatrix_det_contDiffOn univ id (fun i j=>((by fun_prop:ContDiff ℝ ∞ (fun m:R4=>m i j))).contDiffOn))).continuous
  have dn:∀ᶠ y in 𝓝 x,(G y).det≠0:=(dc.continuousAt.comp h.continuousAt).eventually_ne det
  have near:∀ᶠ y in 𝓝 x,ContDiffAt ℝ 2 G y:=(h.of_le (m:=2) (by norm_num)).eventually (by norm_num)
  filter_upwards [near,dn] with y g d;exact c30rWrittenMetricC2CreatesItsConnection G y g d sym

#print axioms c30rC3MetricGivesWholeConnectionGerm
end
end EMClassification.Tod4


