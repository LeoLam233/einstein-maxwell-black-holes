import integration_tod3.SpinActualTheTrueOriginalSwitchGermRechartsIntoACrossingRoomWithoutAnOutsideMaxwellAtlas
import integration_tod3.SpinActualSmoothNativeRepresentativesOfTheInwardFieldsPayTheirOwnFirstJetsAndDivergenceAtTheOriginalFace

/-! A local smooth one-sided representative does not need a separate
switch divergence or a separate current on a crossing chart. Agreement
of its two scalar branches and of the two genuine vector germs with the
original interior book pays both registrations. At ties this uses the
actual fixed intrinsic definition, not a derivative of `max`. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9900000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_one_germ_of_each_of_the_four_original_branches_pays_both_inward_registrations_in_the_true_crossing_chart
    (p x : M) (xp : x∈(A.chart p).source)
    (sym : ∀ q y,y∈(A.chart q).target→(A.metric q y).transpose=A.metric q y)
    (tr : ContDiffAt ℝ 2 (A.transition x p) (A.chart x x))
    (a b u v : SpaceModel→ℝ) (E J U V : SpaceModel→Tangent)
    (ad : DifferentiableAt ℝ a (A.chart p x)) (bd : DifferentiableAt ℝ b (A.chart p x))
    (ed : ∀ i,DifferentiableAt ℝ (fun y=>E y i) (A.chart p x))
    (jd : ∀ i,DifferentiableAt ℝ (fun y=>J y i) (A.chart p x))
    (ud : ∀ i,DifferentiableAt ℝ (fun y=>U y i) (A.chart x x))
    (vd : ∀ i,DifferentiableAt ℝ (fun y=>V y i) (A.chart x x))
    (rg : a ∘ A.transition x p=ᶠ[𝓝 (A.chart x x)]u)
    (sg : b ∘ A.transition x p=ᶠ[𝓝 (A.chart x x)]v)
    (eg : actualNativeSpatialVectorPull (A.transition x p) E=ᶠ[𝓝 (A.chart x x)]U)
    (jg : actualNativeSpatialVectorPull (A.transition x p) J=ᶠ[𝓝 (A.chart x x)]V)
    (d : ℝ) (j : SpaceModel)
    (di : d=actualNativeSwitchIntrinsicDensity (A.metric x) u v U V (A.chart x x))
    (ji : (fun i=>j i)=actualNativeSwitchVector u v U V (A.chart x x)) :
    d=actualNativeSwitchIntrinsicDensity (A.metric p) a b E J (A.chart p x) ∧
    ∀ i,((fderiv ℝ (A.transition x p) (A.chart x x)) j) i=actualNativeSwitchVector a b E J (A.chart p x) i := by
  let y := A.chart x x
  let F := A.transition x p
  let L := actualSpatialJacobian F y
  have xx : x∈(A.chart x).source := A.memSource x
  refine ⟨di.trans (actual_spin_two_true_original_switched_germs_pay_the_same_intrinsic_density_in_an_arbitrary_ambient_crossing_room
    x p x ⟨xx,xp⟩ sym tr u v a b U V E J ad bd ed jd ud vd rg sg eg jg),?_⟩
  have fy : F y=A.chart p x := A.transition_reads xx
  have D : A.metric x y=L.transpose*A.metric p (F y)*L := A.metricTransition x p x ⟨xx,xp⟩
  have pos := A.metricPositive x y ((A.chart x).map_source xx)
  have inv : IsUnit L.det := by
    apply isUnit_iff_ne_zero.mpr
    intro bad
    rw [D,Matrix.det_mul,bad,mul_zero] at pos
    exact lt_irrefl _ pos
  have e : (L⁻¹).mulVec (E (F y))=U y := eg.self_of_nhds
  have k : (L⁻¹).mulVec (J (F y))=V y := jg.self_of_nhds
  have r : a (F y)=u y := rg.self_of_nhds
  have s : b (F y)=v y := sg.self_of_nhds
  have P : L.mulVec (fun i=>j i)=actualNativeSwitchVector a b E J (A.chart p x) := by
    rw [ji]
    unfold actualNativeSwitchVector
    rw [←r,←s,←e,←k,Matrix.mulVec_add,Matrix.mulVec_smul]
    simp only [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ inv,Matrix.one_mulVec,fy]
  exact fun i=>congrFun ((actual_spatial_transfer_vector (fderiv ℝ F y) j).symm.trans P) i

structure ActualOriginalInwardPointSwitchGerm (A : ActualSpatialMetricAtlas M)
    (p x : M) (d : M→ℝ) (j : M→SpaceModel) (a b : SpaceModel→ℝ) (E J : SpaceModel→Tangent) where
  u : SpaceModel→ℝ
  v : SpaceModel→ℝ
  U : SpaceModel→Tangent
  V : SpaceModel→Tangent
  uD : ∀ i,DifferentiableAt ℝ (fun y=>U y i) (A.chart x x)
  vD : ∀ i,DifferentiableAt ℝ (fun y=>V y i) (A.chart x x)
  first : a ∘ A.transition x p=ᶠ[𝓝 (A.chart x x)]u
  second : b ∘ A.transition x p=ᶠ[𝓝 (A.chart x x)]v
  electric : actualNativeSpatialVectorPull (A.transition x p) E=ᶠ[𝓝 (A.chart x x)]U
  shift : actualNativeSpatialVectorPull (A.transition x p) J=ᶠ[𝓝 (A.chart x x)]V
  dRead : d x=actualNativeSwitchIntrinsicDensity (A.metric x) u v U V (A.chart x x)
  jRead : (fun i=>j x i)=actualNativeSwitchVector u v U V (A.chart x x)

def actualNativeCompactInwardTracesFromOnlyTheRegisteredOriginalPointSwitchGerms
    (p : M) (B : Set M) (K W : Set SpaceModel)
    (Kc : IsCompact K) (KW : K⊆W) (Wo : IsOpen W) (Wt : W⊆(A.chart p).target)
    (read : ∀ x∈B,x∈(A.chart p).source ∧ A.chart p x∈K)
    (sym : ∀ q y,y∈(A.chart q).target→(A.metric q y).transpose=A.metric q y)
    (tr : ∀ x∈B,ContDiffAt ℝ 2 (A.transition x p) (A.chart x x))
    (d : M→ℝ) (j : M→SpaceModel) (a b : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (as : ContDiffOn ℝ ∞ a W) (bs : ContDiffOn ℝ ∞ b W)
    (es : ∀ i,ContDiffOn ℝ ∞ (fun y=>E y i) W) (js : ∀ i,ContDiffOn ℝ ∞ (fun y=>J y i) W)
    (agree : ∀ x∈B,ActualOriginalInwardPointSwitchGerm A p x d j a b E J) :
    ActualOriginalCompactInwardChartTraces A d j p := by
  have physical (x : M) (hx : x∈B) :
      d x=actualNativeSwitchIntrinsicDensity (A.metric p) a b E J (A.chart p x) ∧
      ∀ i,((fderiv ℝ (A.transition x p) (A.chart x x)) (j x)) i=actualNativeSwitchVector a b E J (A.chart p x) i := by
    let q := agree x hx
    have xW := KW (read x hx).2
    have point (f : SpaceModel→ℝ) (fs : ContDiffOn ℝ ∞ f W) : DifferentiableAt ℝ f (A.chart p x) :=
      ((fs _ xW).contDiffAt (Wo.mem_nhds xW)).differentiableAt (by simp)
    exact actual_spin_one_germ_of_each_of_the_four_original_branches_pays_both_inward_registrations_in_the_true_crossing_chart
      p x (read x hx).1 sym (tr x hx) a b q.u q.v E J q.U q.V (point a as) (point b bs)
      (fun i=>point _ (es i)) (fun i=>point _ (js i)) q.uD q.vD q.first q.second q.electric q.shift
      (d x) (j x) q.dRead q.jRead
  exact actualNativeInwardTraceBookFromTheTrueOriginalSmoothRepresentatives d j p B K W Kc KW Wo Wt
    (fun y hy=>sym p y (Wt hy)) read a b E J as bs es js (fun x hx=>(physical x hx).1) (fun x hx=>(physical x hx).2)

#print axioms actual_spin_one_germ_of_each_of_the_four_original_branches_pays_both_inward_registrations_in_the_true_crossing_chart
#print axioms actualNativeCompactInwardTracesFromOnlyTheRegisteredOriginalPointSwitchGerms
end
end EMClassification.Tod3.SwitchedFlux
