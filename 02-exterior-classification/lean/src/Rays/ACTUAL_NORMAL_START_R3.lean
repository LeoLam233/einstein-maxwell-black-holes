import RAY_ACTUAL_ROUND_READ_R3
import RAY_ACTUAL_SPHERE_DUAL_R2
import DOC_ACTUAL_FAR_NORMAL_TIME_SIGN_R2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import RAY_ACTUAL_RETREAT_R3

open scoped ContDiff
namespace EMClassification

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {x : E}

theorem smooth_scalar_slot {f : E → ℝ} (h : ContDiffAt ℝ ∞ f x) (v : F) :
    ContDiffAt ℝ ∞ (fun y => f y • v) x := h.smul contDiffAt_const

theorem smooth_linear_slot {f : E → F} (h : ContDiffAt ℝ ∞ f x) (D : F →L[ℝ] G) :
    ContDiffAt ℝ ∞ (fun y => D (f y)) x := D.contDiff.contDiffAt.comp x h

theorem smooth_inverse_slot [CompleteSpace F] {f : E → F →L[ℝ] G}
    (h : ContDiffAt ℝ ∞ f x) (hf : (f x).IsInvertible) :
    ContDiffAt ℝ ∞ (fun y => (f y).inverse) x :=
  hf.contDiffAt_map_inverse.comp (f:=f) x h

end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

open scoped ContDiff

theorem chartB_smooth (p : M) {x : SpaceTimeModel} (hx : x ∈ (extChartAt STModel p).target) :
    ContDiffAt ℝ ∞ (chartB (coordTensor H.g p)) x := by
  unfold chartB
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have h : ContDiffAt ℝ ∞ (fun z => coordTensor H.g p z i j) x :=
    (H.g_smooth p (eAxis i) (eAxis j)).contDiffAt ((isOpen_extChartAt_target p).mem_nhds hx)
  exact smooth_scalar_slot h _

variable {t R : ℝ} {u : SpaceModel} {p : M}

theorem tailSweep_smooth (hu : H.R < ‖u‖) :
    ContMDiffAt 𝓘(ℝ,ℝ × SpaceModel) STModel ∞ H.tailSweep (t,u) := by
  have ho : IsOpen {y : SpaceModel | H.selectedEnd.R₀ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hi := H.selectedEnd.smooth.contMDiffAt (ho.mem_nhds (H.beyond_original_radius.trans hu))
  have h₁ : ContMDiffAt 𝓘(ℝ,ℝ × SpaceModel) RModel ∞ Prod.fst (t,u) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have h₂ : ContMDiffAt 𝓘(ℝ,ℝ × SpaceModel) CutModel ∞ Prod.snd (t,u) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  exact H.flow_smooth.contMDiffAt.comp _ (h₁.prodMk (hi.comp _ h₂))

theorem tailWrite_smooth (hu : H.R < ‖u‖)
    (hp : H.tailSweep (t,u) ∈ (extChartAt STModel p).source) :
    ContDiffAt ℝ ∞ (H.tailWrite p) (t,u) := by
  have he : ContMDiffAt STModel STModel ∞ (extChartAt STModel p) (H.tailSweep (t,u)) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hp)
  exact (he.comp _ (H.tailSweep_smooth hu)).contDiffAt

abbrev tubeB (p : M) := chartB (coordTensor H.g p) ∘ H.tailWrite p
def tubeJ (p : M) (x : ℝ × SpaceModel) : EndDerivative :=
  (fderiv ℝ (H.tailWrite p) x).comp (ContinuousLinearMap.inr ℝ ℝ SpaceModel)
def tubeT (p : M) (x : ℝ × SpaceModel) := fderiv ℝ (H.tailWrite p) x (1,0)
abbrev tubePush (p : M) (x : ℝ × SpaceModel) : SpaceTimeModel →L[ℝ] SpaceTimeModel :=
  chartForward p (H.tailSweep x)
def tubeN (x : ℝ × SpaceModel) : SpaceTimeModel :=
  H.framePush x.1 (H.selectedEnd.ι x.2) (H.selectedEnd.normal x.2)

theorem tubeB_smooth (hu : H.R < ‖u‖) (hp : H.tailSweep (t,u) ∈ (extChartAt STModel p).source) :
    ContDiffAt ℝ ∞ (H.tubeB p) (t,u) :=
  (H.chartB_smooth p ((extChartAt STModel p).map_source hp)).comp (f:=H.tailWrite p) (t,u) (H.tailWrite_smooth hu hp)

theorem tubeJ_smooth (hu : H.R < ‖u‖) (hp : H.tailSweep (t,u) ∈ (extChartAt STModel p).source) :
    ContDiffAt ℝ ∞ (H.tubeJ p) (t,u) :=
  ((H.tailWrite_smooth hu hp).fderiv_right (by simp)).clm_comp contDiffAt_const

theorem tubeT_smooth (hu : H.R < ‖u‖) (hp : H.tailSweep (t,u) ∈ (extChartAt STModel p).source) :
    ContDiffAt ℝ ∞ (H.tubeT p) (t,u) :=
  ((H.tailWrite_smooth hu hp).fderiv_right (by simp)).clm_apply contDiffAt_const

theorem tubeJ_eq (hu : H.R < ‖u‖) (hp : H.tailSweep (t,u) ∈ (extChartAt STModel p).source)
    (v : SpaceModel) : H.tubeJ p (t,u) v = H.tubePush p (t,u) (H.tailSpatial t u v) := by
  have h := H.tailWrite_slots p hu hp 0 v
  rw [zero_smul,zero_add] at h
  exact h

theorem tubeT_eq (hu : H.R < ‖u‖) (hp : H.tailSweep (t,u) ∈ (extChartAt STModel p).source) :
    H.tubeT p (t,u) = H.tubePush p (t,u)
      (H.framePush t (H.selectedEnd.ι u) (H.T (H.selectedEnd.ι u))) := by
  have h := H.tailWrite_slots p hu hp 1 0
  rw [one_smul,map_zero,add_zero] at h
  have he := stationaryGenerator_pushforward H.flow H.T H.complete_generator t (H.selectedEnd.ι u)
    ((H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp))
  exact h.trans (congrArg (H.tubePush p (t,u)) he.symm)

theorem tube_pair (hp : H.tailSweep (t,u) ∈ (extChartAt STModel p).source) (v w : SpaceTimeModel) :
    H.tubeB p (t,u) (H.tubePush p (t,u) v) (H.tubePush p (t,u) w) = H.g (H.tailSweep (t,u)) v w :=
  H.chartPair p hp v w

theorem tube_coeff_pos (hu : H.R < ‖u‖) (hp : H.tailSweep (t,u) ∈ (extChartAt STModel p).source) :
    0 < -(H.tubeB p (t,u) (H.tubeT p (t,u)) (H.tubePush p (t,u) (H.tubeN (t,u)))) := by
  rw [H.tubeT_eq hu hp,H.tube_pair hp]
  exact lt_of_lt_of_eq (H.actualFarNormalTimeCoeff_pos u hu)
    (congrArg Neg.neg (H.framePush_pair t _ _ _).symm)

variable {H}

theorem GoodSphere.tube_frame (h : H.GoodSphere R) (a : ActualEndUnitSphere)
    (hp : H.tailSweep (t,R • a.val) ∈ (extChartAt STModel p).source) :
    ActualSpacelikeFrame (H.tubeB p (t,R • a.val)) (H.tubeJ p (t,R • a.val))
      (H.tubePush p (t,R • a.val) (H.tubeN (t,R • a.val))) := by
  have hu := h.far.trans_eq (H.actualSphereRadius_eq h.far a).symm
  have hf := h.translated_frame a t _ rfl
  refine ⟨chartB_symm H.g H.lorentz _ _,(H.tube_pair hp _ _).trans hf.unit,?_,?_⟩
  · intro v
    rw [H.tubeJ_eq hu hp]
    exact (H.tube_pair hp _ _).trans (hf.normal v)
  intro v
  rw [H.tubeJ_eq hu hp]
  exact le_trans (hf.lower v) (H.tube_pair hp _ _).symm.le

end
end ClassificationInput
end EMClassification

open Function
open scoped ContDiff
namespace EMClassification
noncomputable section

def cutNormal (B : ChartBilinear) (J : EndDerivative) (T : SpaceTimeModel) :=
  (Real.sqrt (-(B (cutPlane B J T) (cutPlane B J T))))⁻¹ • cutPlane B J T

def sphereNull (B : ChartBilinear) (J : EndDerivative) (T : SpaceTimeModel) (a : SpaceModel) :=
  cutNormal B J T + sphereNu B J a

namespace ActualSpacelikeFrame
variable {B : ChartBilinear} {J : EndDerivative} {n : SpaceTimeModel}
    (F : ActualSpacelikeFrame B J n)
include F

theorem cutPlane_len {T : SpaceTimeModel} (hT : 0 < -(B T n)) :
    Real.sqrt (-(B (cutPlane B J T) (cutPlane B J T))) = -(B T n) := by
  rw [F.cutPlane_eq,map_smul B,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,F.unit]
  rw [show -(-(B T n) * (-(B T n) * -1)) = (-(B T n))^2 by ring]
  exact Real.sqrt_sq hT.le

theorem cutNormal_eq {T : SpaceTimeModel} (hT : 0 < -(B T n)) : cutNormal B J T = n := by
  rw [cutNormal,F.cutPlane_len hT,F.cutPlane_eq,inv_smul_smul₀ hT.ne']

theorem nu_unit (a : ActualEndUnitSphere) : B (sphereNu B J a) (sphereNu B J a) = 1 := by
  have he : (sphereNorm B J a)^2 = B (J (sphereDual B J a)) (J (sphereDual B J a)) :=
    Real.sq_sqrt (F.dual_pos a).le
  have h := (F.sphere_norm_pos a).ne'
  rw [sphereNu,map_smul B,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← he]
  field_simp

theorem null_unit (a : ActualEndUnitSphere) :
    B (n + sphereNu B J a) (n + sphereNu B J a) = 0 := by
  have hv : B n (sphereNu B J a) = 0 := by rw [sphereNu,map_smul,F.normal,smul_zero]
  rw [map_add B,add_apply,map_add,map_add,F.unit,hv,F.symm _ n,hv,F.nu_unit a]
  norm_num

theorem null_pair (a : ActualEndUnitSphere) (w : SpaceModel) :
    B (n + sphereNu B J a) (J w) = (sphereNorm B J a)⁻¹ * inner ℝ a.val w := by
  rw [map_add,add_apply,F.normal,zero_add,sphereNu,map_smul,smul_apply,F.dual_eq,smul_eq_mul]

theorem null_normalized (a : ActualEndUnitSphere) {k : SpaceTimeModel}
    (hk : B k k = 0) (ht : B k n < 0)
    (hn : ∀ w, inner ℝ a.val w = 0 → B k (J w) = 0) (hb : 0 < B k (J a.val)) :
    ∃ r : ℝ, 0 < r ∧ k = r • (n + sphereNu B J a) := by
  let b := B k (J a.val)
  let u := sphereDual B J a
  let d := sphereNorm B J a
  have hd : 0 < d := F.sphere_norm_pos a
  have hb' : 0 < b := hb
  obtain ⟨t,v,he⟩ := F.split k
  have hv : v = b • u := by
    have hi : Injective (cutGram B J) := by
      obtain ⟨f,hf⟩ := F.gram_inv
      rw [← hf]
      exact f.injective
    apply hi
    apply ContinuousLinearMap.ext
    intro w
    change B (J v) (J w) = B (J (b • u)) (J w)
    rw [map_smul,map_smul,smul_apply,smul_eq_mul,F.dual_eq]
    have e : B k (J w) = inner ℝ a.val w * b := actual_sphere_covector a ((B k).comp J) hn w
    rw [he,map_add,add_apply,map_smul,smul_apply,F.normal,smul_zero,zero_add] at e
    exact e.trans (mul_comm _ _)
  rw [hv,map_smul] at he
  have hq : B (J u) n = 0 := (F.symm _ _).trans (F.normal u)
  have et : B k n = -t := by
    rw [he,map_add,add_apply,map_smul,map_smul,smul_apply,smul_apply,hq,F.unit,
      smul_eq_mul,smul_zero,add_zero,mul_neg_one]
  have ht' : 0 < t := by linarith
  have hd' : d^2 = B (J u) (J u) := Real.sq_sqrt (F.dual_pos a).le
  have hq' : B k (J u) = b * d^2 := by
    rw [he,map_add,add_apply,map_smul,map_smul,smul_apply,smul_apply,F.normal,smul_zero,
      zero_add,smul_eq_mul,hd']
  have eq : B k (t • n + b • J u) = 0 := he ▸ hk
  rw [map_add,map_smul,map_smul,et,hq',smul_eq_mul,smul_eq_mul] at eq
  have ht'' : t = b*d := by
    have h1 : t^2 = (b*d)^2 := by nlinarith only [eq]
    exact (sq_eq_sq₀ ht'.le (mul_pos hb' hd).le).mp h1
  refine ⟨t,ht',he.trans ?_⟩
  rw [smul_add,sphereNu,smul_smul,ht'',mul_inv_cancel_right₀ hd.ne']

end ActualSpacelikeFrame
end
end EMClassification

open Function
open scoped ContDiff
namespace EMClassification
noncomputable section

set_option maxHeartbeats 600000 in
theorem sphereNull_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : F} {B : F → ChartBilinear} {J : F → EndDerivative} {T : F → SpaceTimeModel}
    {a : F → SpaceModel} {n : SpaceTimeModel} (h : ActualSpacelikeFrame (B x) (J x) n)
    (ht : 0 < -(B x (T x) n)) (ha : a x ∈ Metric.sphere (0:SpaceModel) 1)
    (hB : ContDiffAt ℝ ∞ B x) (hJ : ContDiffAt ℝ ∞ J x) (hT : ContDiffAt ℝ ∞ T x)
    (hA : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (fun y => sphereNull (B y) (J y) (T y) (a y)) x := by
  let w : ActualEndUnitSphere := ⟨a x,ha⟩
  let D : EndDerivative →L[ℝ] ((SpaceTimeModel →L[ℝ] ℝ) →L[ℝ] (SpaceModel →L[ℝ] ℝ)) :=
    (ContinuousLinearMap.compL ℝ SpaceModel SpaceTimeModel ℝ).flip
  have hd : ContDiffAt ℝ ∞ (fun y => D (J y)) x :=
    smooth_linear_slot (F:=EndDerivative) (G:=((SpaceTimeModel →L[ℝ] ℝ) →L[ℝ] (SpaceModel →L[ℝ] ℝ))) hJ D
  have hp : ContDiffAt ℝ ∞ (fun y => cutPull (B y) (J y)) x :=
    hd.clm_comp hB
  have hg : ContDiffAt ℝ ∞ (fun y => (cutGram (B y) (J y)).inverse) x :=
    smooth_inverse_slot (f:=fun y => cutGram (B y) (J y)) (hp.clm_comp hJ) h.gram_inv
  have hq : ContDiffAt ℝ ∞ (fun y => cutPlane (B y) (J y) (T y)) x :=
    hT.sub (hJ.clm_apply (hg.clm_apply (hp.clm_apply hT)))
  have hlen : 0 < -(B x (cutPlane (B x) (J x) (T x)) (cutPlane (B x) (J x) (T x))) :=
    Real.sqrt_pos.mp (lt_of_lt_of_eq ht (h.cutPlane_len ht).symm)
  have hn : ContDiffAt ℝ ∞ (fun y => cutNormal (B y) (J y) (T y)) x :=
    (((Real.contDiffAt_sqrt hlen.ne').comp x ((hB.clm_apply hq).clm_apply hq).neg).inv
      (Real.sqrt_pos.mpr hlen).ne').smul hq
  have hdual : ContDiffAt ℝ ∞ (fun y => innerSL ℝ (a y)) x :=
    (show SpaceModel →L[ℝ] (SpaceModel →L[ℝ] ℝ) from innerSL ℝ).contDiff.contDiffAt.comp x hA
  have hu := hJ.clm_apply (hg.clm_apply hdual)
  have hd := h.dual_pos w
  have hd' : ContDiffAt ℝ ∞ (fun y => sphereNorm (B y) (J y) (a y)) x :=
    (Real.contDiffAt_sqrt hd.ne').comp x ((hB.clm_apply hu).clm_apply hu)
  exact hn.add ((hd'.inv (h.sphere_norm_pos w).ne').smul hu)

end
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

open scoped ContDiff

def sphereVel (t R : ℝ) (a : SpaceModel) :=
  H.tubeN (t,R • a) + sphereNu (H.g (H.tailSweep (t,R • a))) (H.tailSpatial t (R • a)) a

def sphereState (t R : ℝ) (a : SpaceModel) : M × SpaceTimeModel :=
  (H.tailSweep (t,R • a),H.sphereVel t R a)

def helm (p : M) (z : ℝ × SpaceModel) (a : SpaceModel) :=
  sphereNull (H.tubeB p z) (H.tubeJ p z) (H.tubeT p z) a

theorem tubeGram_eq {t : ℝ} {u : SpaceModel} {p : M}
    (hu : H.R < ‖u‖) (hp : H.tailSweep (t,u) ∈ (extChartAt STModel p).source) :
    cutGram (H.tubeB p (t,u)) (H.tubeJ p (t,u)) =
      cutGram (H.g (H.tailSweep (t,u))) (H.tailSpatial t u) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change H.tubeB p (t,u) (H.tubeJ p (t,u) v) (H.tubeJ p (t,u) w) = _
  rw [H.tubeJ_eq hu hp,H.tubeJ_eq hu hp]
  exact H.tube_pair hp _ _

theorem tubeNu_eq {t : ℝ} {u : SpaceModel} {p : M}
    (hu : H.R < ‖u‖) (hp : H.tailSweep (t,u) ∈ (extChartAt STModel p).source)
    (a : SpaceModel) :
    sphereNu (H.tubeB p (t,u)) (H.tubeJ p (t,u)) a =
      H.tubePush p (t,u) (sphereNu (H.g (H.tailSweep (t,u))) (H.tailSpatial t u) a) := by
  unfold sphereNu sphereNorm sphereDual
  rw [H.tubeGram_eq hu hp,H.tubeJ_eq hu hp,map_smul]
  exact congrArg (fun b : ℝ => (Real.sqrt b)⁻¹ • H.tubePush p (t,u)
    (H.tailSpatial t u ((cutGram (H.g (H.tailSweep (t,u))) (H.tailSpatial t u)).inverse (innerSL ℝ a))))
    (H.tube_pair hp _ _)

variable {H} {p : M} {R t : ℝ}

theorem GoodSphere.velocity_read (h : H.GoodSphere R) (a : ActualEndUnitSphere)
    (hp : H.tailSweep (t,R • a.val) ∈ (extChartAt STModel p).source) :
    H.tubePush p (t,R • a.val) (H.sphereVel t R a) = H.helm p (t,R • a.val) a := by
  have hu := h.far.trans_eq (H.actualSphereRadius_eq h.far a).symm
  rw [sphereVel,map_add,helm,sphereNull,(h.tube_frame a hp).cutNormal_eq (H.tube_coeff_pos hu hp),
    H.tubeNu_eq hu hp]

theorem GoodSphere.state_read (h : H.GoodSphere R) (a : ActualEndUnitSphere)
    (hp : H.tailSweep (t,R • a.val) ∈ (extChartAt STModel p).source) :
    phaseIn p (H.sphereState t R a) = (H.tailWrite p (t,R • a.val),H.helm p (t,R • a.val) a) :=
  Prod.ext rfl (h.velocity_read a hp)

theorem GoodSphere.state_null (h : H.GoodSphere R) (a : ActualEndUnitSphere) (t : ℝ) :
    H.g (H.tailSweep (t,R • a.val)) (H.sphereVel t R a) (H.sphereVel t R a) = 0 :=
  (h.translated_frame a t _ rfl).null_unit a

theorem GoodSphere.state_normal (h : H.GoodSphere R) (a : ActualEndUnitSphere) (t : ℝ)
    {w : SpaceModel} (hw : inner ℝ (R • a.val) w = 0) :
    H.g (H.tailSweep (t,R • a.val)) (H.sphereVel t R a) (H.tailSpatial t (R • a.val) w) = 0 := by
  rw [real_inner_smul_left] at hw
  have hv := (mul_eq_zero.mp hw).resolve_left (H.actualSphereRadius_pos h.far).ne'
  exact ((h.translated_frame a t _ rfl).null_pair a w).trans (by rw [hv,mul_zero])

theorem GoodSphere.helm_smooth (h : H.GoodSphere R) (a : ActualEndUnitSphere)
    (hp : H.tailSweep (t,R • a.val) ∈ (extChartAt STModel p).source) :
    ContDiffAt ℝ ∞ (fun b => H.helm p (t,R • b) b) a.val := by
  have hu := h.far.trans_eq (H.actualSphereRadius_eq h.far a).symm
  let g (b : SpaceModel) := (t,R • b)
  have hg : ContDiffAt ℝ ∞ g a.val :=
    contDiffAt_const.prodMk (contDiffAt_id.const_smul R)
  exact sphereNull_smooth (B:=H.tubeB p ∘ g) (J:=H.tubeJ p ∘ g) (T:=H.tubeT p ∘ g)
    (a:=id) (h.tube_frame a hp) (H.tube_coeff_pos hu hp) a.property
    ((H.tubeB_smooth hu hp).comp (f:=g) a.val hg) ((H.tubeJ_smooth hu hp).comp (f:=g) a.val hg)
    ((H.tubeT_smooth hu hp).comp (f:=g) a.val hg) contDiffAt_id

end
end ClassificationInput
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
namespace NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)

theorem k1_future_pair (w : SpaceTimeModel)
    (hw : FutureTimelike H.g H.timeDirection (H.coverPoint x0 y) w) :
    H.g (H.coverPoint x0 y) L.k1 w < 0 := by
  have ha := L.D.at_source L.dst
  have hc : ChartCausal L.D.G L.D.V (L.D.coord y) L.v1 :=
    (chartCausal_read H.g H.timeDirection L.D.center _ ha _).mpr L.k1_causal
  have ht : ChartTimelike L.D.G L.D.V (L.D.coord y) (L.dstWrite w) := by
    refine ⟨lt_of_eq_of_lt (H.chartPair _ ha w w) hw.1,?_⟩
    have he := chartB_read_time H.g H.timeDirection L.D.center _ ha (L.dstWrite w)
    dsimp only at he
    rw [show chartBackward L.D.center (H.coverPoint x0 y) (L.dstWrite w) = w
      from chartBackward_forward _ _ ha w] at he
    exact lt_of_eq_of_lt he hw.2
  have hm := (L.arc_true 1 (right_mem_Icc.mpr zero_le_one)).1
  rw [L.arc_one] at hm
  exact lt_of_eq_of_lt (chartB_read_right H.g _ _ ha L.v1 w).symm (L.D.cone.future_pair hm hc ht)

end NormalLeg
end
end ClassificationInput
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x0 hR)

abbrev endTangent := H.sphereVel E.time R E.final

theorem end_state : H.sphereState E.time R E.final =
    (H.coverPoint x0 E.finish,E.endTangent) :=
  Prod.ext E.finish_read.symm rfl

theorem end_future_n :
    FutureTimelike H.g H.timeDirection (H.coverPoint x0 E.finish)
      (H.tubeN (E.time,R • E.final.val)) := by
  have hu := hR.trans_eq (H.actualSphereRadius_eq hR E.final).symm
  have hn := H.selectedEnd.normal_actual _ (H.beyond_original_radius.trans hu)
  rw [E.finish_read]
  exact H.stationary_futureTimelike E.time _ _ hn.2.1

theorem end_scale (h : H.GoodSphere R)
    (L : H.NormalLeg x0 x E.finish) (hx : H.coverReach x0 E.start x) :
    ∃ r : ℝ, 0 < r ∧ (show SpaceTimeModel from L.k1) = r • E.endTangent := by
  have hk := L.k1_sq.trans (L.null_of_achronal (E.no_strict_link hx Relation.ReflTransGen.refl))
  have hb := E.final_radial_pos L hx h.closed (h.floor E.final)
  have ht := L.k1_future_pair _ E.end_future_n
  have he := (h.translated_frame E.final E.time _ E.finish_read).null_normalized E.final
    (k:=L.k1) hk ht (E.end_normal L hx) hb
  let B (p : M) : ChartBilinear := H.g p
  let P (b : ChartBilinear) := ∃ r : ℝ, 0 < r ∧ (show SpaceTimeModel from L.k1) =
    r • (H.tubeN (E.time,R • E.final.val) + sphereNu b E.spatial E.final.val)
  exact Eq.mp (congrArg (fun p => P (B p)) E.finish_read) he

end ActualSphereRay
end
end ClassificationInput
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x0 hR)

open scoped ContDiff

theorem read_deriv {p : M} {u : SpaceModel} (hu : H.R < ‖u‖)
    (hp : H.tailSweep (E.time,u) ∈ (extChartAt STModel p).source) :
    fderiv ℝ (E.readMap p) u = H.tubeJ p (E.time,u) := by
  have h : HasFDerivAt (fun q : SpaceModel => (E.time,q)) (ContinuousLinearMap.inr ℝ ℝ SpaceModel) u :=
    (hasFDerivAt_const E.time u).prodMk (hasFDerivAt_id (𝕜:=ℝ) u)
  exact ((H.tailWrite_diff p hu hp).hasFDerivAt.comp u h).fderiv

theorem normal_read (h : H.GoodSphere R) {p : M} (a : ActualEndUnitSphere)
    (hp : H.tailSweep (E.time,R • a.val) ∈ (extChartAt STModel p).source)
    (r : ℝ) {w : SpaceModel} (hw : inner ℝ (R • a.val) w = 0) :
    chartB (coordTensor H.g p) (E.readMap p (R • a.val))
      (r • H.helm p (E.time,R • a.val) a) (fderiv ℝ (E.readMap p) (R • a.val) w) = 0 := by
  have hu := h.far.trans_eq (H.actualSphereRadius_eq h.far a).symm
  rw [map_smul,smul_apply,← h.velocity_read a hp,E.read_deriv hu hp,H.tubeJ_eq hu hp]
  exact (congrArg (fun b : ℝ => r • b)
    ((H.tube_pair hp _ _).trans (h.state_normal a E.time hw))).trans (smul_zero _)

theorem null_read (h : H.GoodSphere R) {p : M} (a : ActualEndUnitSphere)
    (hp : H.tailSweep (E.time,R • a.val) ∈ (extChartAt STModel p).source)
    (r : ℝ) :
    chartB (coordTensor H.g p) (E.readMap p (R • a.val))
      (r • H.helm p (E.time,R • a.val) a) (r • H.helm p (E.time,R • a.val) a) = 0 := by
  have he : chartB (coordTensor H.g p) (E.readMap p (R • a.val))
      (H.helm p (E.time,R • a.val) a) (H.helm p (E.time,R • a.val) a) = 0 := by
    rw [← h.velocity_read a hp]
    exact (H.tube_pair hp _ _).trans (h.state_null a E.time)
  simp only [map_smul,smul_apply,he,smul_zero]

def launch (r : ℝ) (b : SpaceModel) := phaseScale r (H.sphereState E.time R b)

theorem launch_read (h : H.GoodSphere R) {p : M} (a : ActualEndUnitSphere)
    (hp : H.tailSweep (E.time,R • a.val) ∈ (extChartAt STModel p).source) (r : ℝ) :
    phaseIn p (E.launch r a) = (E.readMap p (R • a.val),r • H.helm p (E.time,R • a.val) a) := by
  rw [launch,phaseScale_read,h.state_read a hp]
  rfl

theorem launch_src {p : M} (hp : H.coverPoint x0 E.finish ∈ (extChartAt STModel p).source)
    {c : ℝ → SpaceModel} {v : SpaceModel} (hc : HasDerivAt c v 0) (hc0 : c 0 = E.final.val) :
    ∀ᶠ s in 𝓝 (0:ℝ), H.tailSweep (E.time,R • c s) ∈ (extChartAt STModel p).source := by
  have ht : Tendsto (fun s => (E.time,R • c s)) (𝓝 (0:ℝ)) (𝓝 (E.time,R • E.final.val)) :=
    by rw [← hc0]; exact tendsto_const_nhds.prodMk_nhds (hc.const_smul R).continuousAt.tendsto
  have hu := hR.trans_eq (H.actualSphereRadius_eq hR E.final).symm
  rw [E.finish_read] at hp
  exact ((H.tailSweep_smooth hu).continuousAt.tendsto.comp ht).eventually
    ((isOpen_extChartAt_source p).eventually_mem hp)

end ActualSphereRay
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.smooth_scalar_slot
#print axioms EMClassification.smooth_linear_slot
#print axioms EMClassification.smooth_inverse_slot
#print axioms EMClassification.ClassificationInput.chartB_smooth
#print axioms EMClassification.ClassificationInput.tailSweep_smooth
#print axioms EMClassification.ClassificationInput.tailWrite_smooth
#print axioms EMClassification.ClassificationInput.tubeB_smooth
#print axioms EMClassification.ClassificationInput.tubeJ_smooth
#print axioms EMClassification.ClassificationInput.tubeT_smooth
#print axioms EMClassification.ClassificationInput.tubeJ_eq
#print axioms EMClassification.ClassificationInput.tubeT_eq
#print axioms EMClassification.ClassificationInput.tube_pair
#print axioms EMClassification.ClassificationInput.tube_coeff_pos
#print axioms EMClassification.ClassificationInput.GoodSphere.tube_frame
#print axioms EMClassification.ActualSpacelikeFrame.cutPlane_len
#print axioms EMClassification.ActualSpacelikeFrame.cutNormal_eq
#print axioms EMClassification.ActualSpacelikeFrame.nu_unit
#print axioms EMClassification.ActualSpacelikeFrame.null_unit
#print axioms EMClassification.ActualSpacelikeFrame.null_pair
#print axioms EMClassification.ActualSpacelikeFrame.null_normalized
#print axioms EMClassification.sphereNull_smooth
#print axioms EMClassification.ClassificationInput.tubeGram_eq
#print axioms EMClassification.ClassificationInput.tubeNu_eq
#print axioms EMClassification.ClassificationInput.GoodSphere.velocity_read
#print axioms EMClassification.ClassificationInput.GoodSphere.state_read
#print axioms EMClassification.ClassificationInput.GoodSphere.state_null
#print axioms EMClassification.ClassificationInput.GoodSphere.state_normal
#print axioms EMClassification.ClassificationInput.GoodSphere.helm_smooth
#print axioms EMClassification.ClassificationInput.NormalLeg.k1_future_pair
#print axioms EMClassification.ClassificationInput.ActualSphereRay.end_state
#print axioms EMClassification.ClassificationInput.ActualSphereRay.end_future_n
#print axioms EMClassification.ClassificationInput.ActualSphereRay.end_scale
#print axioms EMClassification.ClassificationInput.ActualSphereRay.read_deriv
#print axioms EMClassification.ClassificationInput.ActualSphereRay.normal_read
#print axioms EMClassification.ClassificationInput.ActualSphereRay.null_read
#print axioms EMClassification.ClassificationInput.ActualSphereRay.launch_read
#print axioms EMClassification.ClassificationInput.ActualSphereRay.launch_src
