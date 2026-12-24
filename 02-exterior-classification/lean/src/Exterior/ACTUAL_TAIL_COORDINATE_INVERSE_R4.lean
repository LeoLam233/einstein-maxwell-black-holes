import DOC_ACTUAL_TAIL_SWEEP_SLOTS_R2
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import GEODESIC_ACTUAL_SPHERE_RADIAL_SIDE
import DOC_ACTUAL_COVER_TAIL_PATH
import GEODESIC_ACTUAL_SPHERE_NORMAL_R2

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

def TailFloor (u : SpaceModel) : Prop := ∀ (t : ℝ) (v : SpaceModel),
    (1/2:ℝ) * ‖v‖^2 ≤ H.g (H.tailSweep (t,u)) (H.tailSpatial t u v) (H.tailSpatial t u v)

theorem tail_timelike (t : ℝ) {u : SpaceModel} (hu : H.R < ‖u‖) :
    FutureTimelike H.g H.timeDirection (H.tailSweep (t,u)) (H.T (H.tailSweep (t,u))) :=
  H.futureGeneratorOnOriginalTailOrbit (x:=H.selectedEnd.ι u) ⟨u,hu,rfl⟩ t

theorem tailIndependent {u : SpaceModel} (hu : H.R < ‖u‖) (hF : H.TailFloor u)
    (t a : ℝ) (v : SpaceModel)
    (he : a • H.T (H.tailSweep (t,u)) + H.tailSpatial t u v = 0) : a = 0 ∧ v = 0 := by
  let B := H.g (H.tailSweep (t,u))
  let T := H.T (H.tailSweep (t,u))
  have hT : B T T < 0 := (H.tail_timelike t hu).1
  have hw : H.tailSpatial t u v = -(a • T) := eq_neg_of_add_eq_zero_right he
  have h := hF t v
  change (1/2:ℝ) * ‖v‖^2 ≤ B (H.tailSpatial t u v) (H.tailSpatial t u v) at h
  simp only [hw,map_neg,neg_apply,neg_neg,map_smul,smul_apply,smul_eq_mul,mul_neg] at h
  rw [← mul_assoc,← sq] at h
  have ha : a = 0 := by
    by_contra hne
    exact (not_lt_of_ge ((by positivity : (0:ℝ) ≤ 1/2 * ‖v‖^2).trans h))
      (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hne) hT)
  rw [ha,zero_pow (by decide : 2 ≠ 0),zero_mul] at h
  exact ⟨ha,norm_eq_zero.mp (by nlinarith [norm_nonneg v])⟩

theorem tailWrite_leftInverse (p : M) {t : ℝ} {u : SpaceModel} (hu : H.R < ‖u‖)
    (hF : H.TailFloor u) (hp : H.tailSweep (t,u) ∈ (extChartAt STModel p).source) :
    ∃ D : SpaceTimeModel →L[ℝ] (ℝ × SpaceModel),
      LeftInverse D (fderiv ℝ (H.tailWrite p) (t,u)) := by
  let A := fderiv ℝ (H.tailWrite p) (t,u)
  have hin : Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    rintro ⟨a,v⟩ he
    have hj := congrArg (chartBackward p (H.tailSweep (t,u))) he
    unfold A at hj
    rw [H.tailWrite_slots p hu hp,chartBackward_forward p _ hp,map_zero] at hj
    obtain ⟨ha,hv⟩ := H.tailIndependent hu hF t a v hj
    exact Prod.ext ha hv
  have he : Module.finrank ℝ (ℝ × SpaceModel) = Module.finrank ℝ SpaceTimeModel := by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=A.toLinearMap) he).mp hin
  let U := (LinearEquiv.ofBijective A.toLinearMap ⟨hin,hsur⟩).toContinuousLinearEquiv
  exact ⟨U.symm.toContinuousLinearMap,U.symm_apply_apply⟩

theorem tailRead_jet {u : SpaceModel} {t : ℝ} (hu : H.R < ‖u‖) (hF : H.TailFloor u)
    {b : ℝ} (r : ℝ → ℝ × SpaceModel) (hr : r b = (t,u)) (hc : ContinuousAt r b)
    (c : ℝ → M) (hphys : H.tailSweep ∘ r =ᶠ[𝓝 b] c)
    (hd : MDifferentiableAt RModel STModel c b) :
    ∃ (a : ℝ) (v : SpaceModel), HasDerivAt (fun s => (r s).2) v b ∧
      velocity c b = a • H.T (H.tailSweep (t,u)) + H.tailSpatial t u v := by
  let p := c b
  have he : H.tailSweep (t,u) = c b := (congrArg H.tailSweep hr.symm).trans hphys.self_of_nhds
  have hp : c b ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  have hp' : H.tailSweep (t,u) ∈ (extChartAt STModel p).source := he.symm ▸ hp
  obtain ⟨J,hJ⟩ := H.tailWrite_leftInverse p hu hF hp'
  have hs : HasFDerivAt (H.tailWrite p) (fderiv ℝ (H.tailWrite p) (t,u)) (r b) := by
    rw [hr]
    exact (H.tailWrite_diff p hu hp').hasFDerivAt
  obtain ⟨hdp,_⟩ := chronologyActualForwardChartJet c p b hd hp
  have hc' : HasDerivAt (extChartAt STModel p ∘ c) (chartForward p (c b) (velocity c b)) b := hdp
  have hcomp : H.tailWrite p ∘ r =ᶠ[𝓝 b] extChartAt STModel p ∘ c := hphys.fun_comp _
  have hD : HasDerivAt r (deriv r b) b :=
    (HasFDerivAt.of_comp_of_leftInverse hc hs hc'.hasFDerivAt hcomp hJ).differentiableAt.hasDerivAt
  have hder := (hs.comp_hasDerivAt b hD).unique (hc'.congr_of_eventuallyEq hcomp)
  obtain ⟨a,v,heq⟩ : ∃ (a : ℝ) (v : SpaceModel), deriv r b = (a,v) :=
    ⟨(deriv r b).1,(deriv r b).2,rfl⟩
  rw [heq] at hD hder
  refine ⟨a,v,(ContinuousLinearMap.snd ℝ ℝ SpaceModel).hasFDerivAt.comp_hasDerivAt b hD,?_⟩
  rw [H.tailWrite_slots p hu hp'] at hder
  have hq : chartForward p (c b) (velocity c b) =
      chartForward p (H.tailSweep (t,u)) (velocity c b) :=
    congrArg (fun y => chartForward p y (velocity c b)) he.symm
  have hj := congrArg (chartBackward p (H.tailSweep (t,u))) (hder.trans hq).symm
  rw [chartBackward_forward p _ hp'] at hj
  exact (chartBackward_forward p _ hp' (velocity c b)).symm.trans hj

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

variable {H : ClassificationInput (M:=M) (S:=S)} {R : ℝ} {t : ℝ}

theorem tailNull_radial_pair {a : ActualEndUnitSphere} (hR : H.R < R)
    (hF : H.TailFloor (R • a.val))
    (k : TVec (H.tailSweep (t,R • a.val)))
    (hc : FutureCausal H.g H.timeDirection (H.tailSweep (t,R • a.val)) k)
    (hk : H.g (H.tailSweep (t,R • a.val)) k k = 0)
    (hn : ∀ w, inner ℝ a.val w = 0 →
      H.g (H.tailSweep (t,R • a.val)) k (H.tailSpatial t (R • a.val) w) = 0)
    (s : ℝ) (v : SpaceModel)
    (he : k = s • H.T (H.tailSweep (t,R • a.val)) + H.tailSpatial t (R • a.val) v) :
    0 < inner ℝ a.val v * H.g (H.tailSweep (t,R • a.val)) k (H.tailSpatial t (R • a.val) a.val) := by
  let u := R • a.val
  let x := H.tailSweep (t,u)
  let B := H.g x
  let T := H.T x
  let J := H.tailSpatial t u
  have h0 : k ≠ 0 := by
    intro h
    have hh := hc.2
    rw [h,map_zero,zero_apply] at hh
    exact lt_irrefl _ hh
  have hh : H.R < ‖u‖ := hR.trans_eq (H.actualSphereRadius_eq hR a).symm
  have hT : B T T < 0 := (H.tail_timelike t hh).1
  have hpos : (1/2:ℝ) * ‖v‖^2 ≤ B (J v) (J v) := hF t v
  have hs : s ≠ 0 := by
    intro h
    have hkv : k = J v := by rw [he,h,zero_smul,zero_add]
    rw [← hkv] at hpos
    have hv : v = 0 := norm_eq_zero.mp (by
      have hk0 : B k k = 0 := hk
      nlinarith [norm_nonneg v])
    exact h0 (hkv.trans (by rw [hv,map_zero]))
  have hsub : s • T = k - J v := eq_sub_of_add_eq he.symm
  have hneg : B (k - J v) (k - J v) < 0 := by
    rw [← hsub]
    simp only [map_smul,smul_apply,smul_eq_mul]
    rw [← mul_assoc,← sq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hs) hT
  have hsym : B (J v) k = B k (J v) := actualMetric_symmetry H.g H.lorentz x _ _
  simp only [map_sub,sub_apply,hsym] at hneg
  have hp : 0 < B k (J v) := by
    have hk0 : B k k = 0 := hk
    nlinarith [sq_nonneg ‖v‖]
  let G := (B k).comp J
  exact hp.trans_eq (actual_sphere_covector a G hn v)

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

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside} {R : ℝ}
    {hR : H.R < R} {F : ActualEndUnitSphere → actualPathClassCover x0}
    {x y : actualPathClassCover x0}

theorem TailSheet.crossing (D : H.TailSheet x0 hR F)
    (L : H.NormalLeg x0 x y) (hnull : L.world = 0)
    (a : ActualEndUnitSphere) (t b : ℝ) (hb : b ∈ Icc (0:ℝ) 1)
    (hq : L.lifted b = D.eval (t,H.sphereLabel hR a))
    (hf : H.TailFloor (R • a.val))
    (havoid : ∀ s ∈ Ioo (0:ℝ) 1, L.lifted s ∉ D.openSide)
    (hn : ∀ w, inner ℝ a.val w = 0 →
      H.g (L.physical b) (velocity L.physical b) (H.tailSpatial t (R • a.val) w) = 0) :
    (b = 0 → H.g (L.physical b) (velocity L.physical b) (H.tailSpatial t (R • a.val) a.val) < 0) ∧
    (b = 1 → 0 < H.g (L.physical b) (velocity L.physical b) (H.tailSpatial t (R • a.val) a.val)) := by
  obtain ⟨r,hr,hc,he,hside⟩ := D.read_curve L hb hq
  have hr' : r b = (t,R • a.val) := hr
  have hu := hR.trans_eq (H.actualSphereRadius_eq hR a).symm
  obtain ⟨s,v,hv,hk⟩ := H.tailRead_jet (t:=t) hu hf r hr' hc L.physical he (L.physical_jet b hb).1
  have hp : H.tailSweep (t,R • a.val) = L.physical b :=
    (congrArg H.tailSweep hr'.symm).trans he.self_of_nhds
  let k := velocity L.physical b
  have hca : FutureCausal H.g H.timeDirection (H.tailSweep (t,R • a.val)) k := by
    rw [hp]
    exact L.physical_causal b hb
  have hku : H.g (H.tailSweep (t,R • a.val)) k k = 0 := by
    rw [hp]
    exact L.physical_null hnull b hb
  have hn' (w : SpaceModel) (hw : inner ℝ a.val w = 0) :
      H.g (H.tailSweep (t,R • a.val)) k (H.tailSpatial t (R • a.val) w) = 0 := by
    rw [hp]
    exact hn w hw
  have hpos := tailNull_radial_pair (t:=t) (a:=a) hR hf k hca hku hn' s v hk
  rw [hp] at hpos
  have hpre : ∀ᶠ τ in 𝓝 b, τ ∈ Ioo (0:ℝ) 1 → ‖(r τ).2‖ ≤ R :=
    hside.mono (fun τ hh hτ => hh (havoid τ hτ))
  have hr0 : (r b).2 = R • a.val := congrArg Prod.snd hr'
  constructor
  · rintro rfl
    have hle := actual_incoming_deriv (u:=fun τ => (r τ).2) a (H.actualSphereRadius_pos hR)
      hr0 hv hpre
    exact (mul_pos_iff.mp hpos).resolve_left (fun h => hle.not_gt h.1) |>.2
  · rintro rfl
    have hle := actual_outgoing_deriv (u:=fun τ => (r τ).2) a (H.actualSphereRadius_pos hR)
      hr0 hv hpre
    exact (mul_pos_iff.mp hpos).resolve_right (fun h => hle.not_gt h.1) |>.2

end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.tail_timelike
#print axioms EMClassification.ClassificationInput.tailIndependent
#print axioms EMClassification.ClassificationInput.tailWrite_leftInverse
#print axioms EMClassification.ClassificationInput.tailRead_jet
#print axioms EMClassification.ClassificationInput.tailNull_radial_pair
#print axioms EMClassification.ClassificationInput.TailSheet.crossing
