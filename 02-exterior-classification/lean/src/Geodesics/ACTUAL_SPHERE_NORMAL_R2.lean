import DOC_ACTUAL_FAR_SPHERE_LIFTS_R2
import Mathlib.Analysis.Calculus.Deriv.Inv
import GEODESIC_ACTUAL_NO_CORNER

open Set Function Filter
open scoped Manifold Topology ContDiff
namespace EMClassification
noncomputable section

/-- Rational great-circle variation. Unlike normalized trigonometric
coordinates it works unaltered when the requested velocity is zero. -/
def actualSphereJet (a : ActualEndUnitSphere) (v : SpaceModel) (t : ℝ) : SpaceModel :=
  let q := ‖v‖^2 * t^2 / 4
  (1+q)⁻¹ • ((1-q) • a.val + t • v)

theorem actualSphereJet_mem (a : ActualEndUnitSphere) (v : SpaceModel)
    (hv : inner ℝ a.val v = 0) (t : ℝ) :
    actualSphereJet a v t ∈ ActualEndUnitSphere := by
  have ha : inner ℝ a.val a.val = 1 := by
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere a,one_pow]
  have hv' : inner ℝ v a.val = 0 := by rw [real_inner_comm,hv]
  let q := ‖v‖^2 * t^2 / 4
  have h0 : 0 < 1+q := by unfold q;positivity
  have h : inner ℝ (actualSphereJet a v t) (actualSphereJet a v t) = 1 := by
    unfold actualSphereJet
    simp only [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
      ha,hv,hv',show inner ℝ v v = ‖v‖^2 from real_inner_self_eq_norm_sq v]
    dsimp only [q] at h0
    field_simp
    ring
  rw [real_inner_self_eq_norm_sq] at h
  apply Metric.mem_sphere.mpr
  rw [dist_zero_right]
  nlinarith only [h,norm_nonneg (actualSphereJet a v t)]

theorem actualSphereJet_zero (a : ActualEndUnitSphere) (v : SpaceModel) :
    actualSphereJet a v 0 = a.val := by simp [actualSphereJet]

theorem actualSphereJet_deriv (a : ActualEndUnitSphere) (v : SpaceModel) :
    HasDerivAt (actualSphereJet a v) v 0 := by
  let q := fun t : ℝ => ‖v‖^2 * t^2 / 4
  have hq : HasDerivAt q 0 0 := by
    have h := (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (‖v‖^2)).div_const 4
    simpa using h
  have h0 : q 0 = 0 := by simp [q]
  have hi := (hq.const_add 1).inv (by rw [h0,add_zero];norm_num)
  have ha := (hq.const_sub 1).smul_const a.val
  have hb := (hasDerivAt_id' (0:ℝ)).smul_const v
  have h := hi.smul (ha.add hb)
  simp only [h0,neg_zero,zero_div,zero_smul,one_smul,add_zero,zero_add,Pi.inv_apply,inv_one] at h
  exact h

noncomputable def actualSphereVariation (a : ActualEndUnitSphere) (v : SpaceModel)
    (hv : inner ℝ a.val v = 0) (t : ℝ) : ActualEndUnitSphere :=
  ⟨actualSphereJet a v t,actualSphereJet_mem a v hv t⟩

theorem actualSphereVariation_zero (a : ActualEndUnitSphere) (v : SpaceModel)
    (hv : inner ℝ a.val v = 0) : actualSphereVariation a v hv 0 = a :=
  Subtype.ext (actualSphereJet_zero a v)

theorem actualSphereVariation_cont (a : ActualEndUnitSphere) (v : SpaceModel)
    (hv : inner ℝ a.val v = 0) : ContinuousAt (actualSphereVariation a v hv) 0 :=
  Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (actualSphereJet_deriv a v).continuousAt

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

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0} {R : ℝ} {hR : H.R < R}

namespace ActualFirstConnector
variable (E : H.ActualFirstConnector x0 hR)

theorem start_orthogonal (L : H.NormalLeg x0 E.start y)
    (hy : H.coverReach x0 y E.finish)
    {w : TVec (H.coverPoint x0 E.start)} {c : ℝ → actualPathClassCover x0}
    (hc : H.CoverJet x0 E.start w c)
    (hs : ∀ t, c t ∈ range E.first) :
    H.g (H.coverPoint x0 E.start) L.k0 w = 0 := by
  have hl := L.null_of_achronal (E.no_strict_link Relation.ReflTransGen.refl hy)
  have hh (t : ℝ) : ¬ H.coverStrict x0 (c t) y := by
    intro h
    obtain ⟨a,ha⟩ := hs t
    rw [← ha] at h
    exact E.achronal a E.final ((H.actualCover_pushup x0 hy).1 _ h)
  apply le_antisymm
  · apply le_of_not_gt
    intro he
    obtain ⟨t,ht⟩ := (L.shorten_start hl hc he).exists
    exact hh t ht
  · apply le_of_not_gt
    intro he
    have h : 0 < H.g (H.coverPoint x0 E.start) L.k0 (-w) := by
      rw [map_neg];exact neg_pos.mpr he
    obtain ⟨t,ht⟩ := (L.shorten_start hl hc.reverse h).exists
    exact hh (-t) ht

theorem end_orthogonal (L : H.NormalLeg x0 x E.finish)
    (hx : H.coverReach x0 E.start x)
    {w : TVec (H.coverPoint x0 E.finish)} {c : ℝ → actualPathClassCover x0}
    (hc : H.CoverJet x0 E.finish w c)
    (hs : ∀ t, c t ∈ range (H.actualCoverOrbitEval x0 E.time ∘ E.last)) :
    H.g (H.coverPoint x0 E.finish) L.k1 w = 0 := by
  have hl := L.null_of_achronal (E.no_strict_link hx Relation.ReflTransGen.refl)
  have hh (t : ℝ) : ¬ H.coverStrict x0 x (c t) := by
    intro h
    obtain ⟨a,ha⟩ := hs t
    rw [← ha] at h
    exact E.achronal E.initial a ((H.actualCover_pushup x0 hx).2 _ h)
  apply le_antisymm
  · apply le_of_not_gt
    intro he
    have h : H.g (H.coverPoint x0 E.finish) L.k1 (-w) < 0 := by
      rw [map_neg];exact neg_neg_of_pos he
    obtain ⟨t,ht⟩ := (L.shorten_end hl hc.reverse h).exists
    exact hh (-t) ht
  · apply le_of_not_gt
    intro he
    obtain ⟨t,ht⟩ := (L.shorten_end hl hc he).exists
    exact hh t ht

theorem joint_matching (L : H.NormalLeg x0 x y) (K : H.NormalLeg x0 y z)
    (hx : H.coverReach x0 E.start x) (hz : H.coverReach x0 z E.finish) :
    ∃ r : ℝ, 0 < r ∧ K.k0 = r • L.k1 :=
  L.no_corner K
    (L.null_of_achronal (E.no_strict_link hx (Relation.ReflTransGen.trans K.link hz)))
    (K.null_of_achronal (E.no_strict_link (Relation.ReflTransGen.trans hx L.link) hz))
    (E.no_strict_link hx hz)

end ActualFirstConnector

theorem actualSphereTangentLift (hR : H.R < R) (L : ActualEndUnitSphere → actualPathClassCover x0)
    (hL : Continuous L) (f : SpaceModel → M)
    (he : ∀ a, H.coverPoint x0 (L a) = f (R • a.val))
    (a : ActualEndUnitSphere) (hf : MDifferentiableAt CutModel STModel f (R • a.val))
    (v : SpaceModel) (hv : inner ℝ a.val v = 0) :
    ∃ c : ℝ → actualPathClassCover x0,
      H.CoverJet x0 (L a) (mfderiv CutModel STModel f (R • a.val) v) c ∧
      ∀ t, c t ∈ range L := by
  let w := R⁻¹ • v
  have hw : inner ℝ a.val w = 0 := by unfold w;rw [real_inner_smul_right,hv,mul_zero]
  let b := actualSphereVariation a w hw
  let q := fun t => R • actualSphereJet a w t
  have hq0 : q 0 = R • a.val := by unfold q; rw [actualSphereJet_zero]
  have hq : HasDerivAt q v 0 := by
    have h := (actualSphereJet_deriv a w).const_smul R
    rw [show R • w = v from smul_inv_smul₀ (H.actualSphereRadius_pos hR).ne' v] at h
    exact h
  have hm : MDifferentiableAt RModel CutModel q 0 := hq.differentiableAt.mdifferentiableAt
  have hd : MDifferentiableAt CutModel STModel f (q 0) := hq0.symm ▸ hf
  have hvq : mfderiv RModel CutModel q 0 (show TangentSpace RModel (0:ℝ) from (1:ℝ)) =
      (show TangentSpace CutModel (q 0) from v) := by
    rw [mfderiv_eq_fderiv,hq.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ v
  have heq : H.coverPoint x0 ∘ (L ∘ b) =ᶠ[𝓝 0] f ∘ q :=
    Eventually.of_forall (fun t => he (b t))
  have h0 : (L ∘ b) 0 = L a := congrArg L (actualSphereVariation_zero a w hw)
  have hcont : ContinuousAt (L ∘ b) 0 := hL.continuousAt.comp (actualSphereVariation_cont a w hw)
  refine ⟨L ∘ b,CoverJet.of_projected h0 hcont (f ∘ q) heq (hd.comp _ hm) ?_,
    fun t => mem_range_self (b t)⟩
  have hcomp := congrArg
    (fun K : TangentSpace RModel (0:ℝ) →L[ℝ] TVec (f (q 0)) =>
      K (show TangentSpace RModel (0:ℝ) from (1 : ℝ))) (mfderiv_comp (0:ℝ) hd hm)
  exact hcomp.trans ((congrArg (mfderiv CutModel STModel f (q 0)) hvq).trans
    (congrArg (fun p => mfderiv CutModel STModel f p v) hq0))

theorem actualSphereEnd_differentiable (hR : H.R < R) (a : ActualEndUnitSphere) :
    MDifferentiableAt CutModel STModel H.selectedEnd.ι (R • a.val) := by
  have hopen : IsOpen {z : SpaceModel | H.selectedEnd.R₀ < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  have hm : R • a.val ∈ {z : SpaceModel | H.selectedEnd.R₀ < ‖z‖} :=
    H.beyond_original_radius.trans (lt_of_lt_of_eq hR (H.actualSphereRadius_eq hR a).symm)
  exact (H.selectedEnd.smooth.contMDiffAt (hopen.mem_nhds hm)).mdifferentiableAt (by simp)

namespace ActualFirstConnector
variable (E : H.ActualFirstConnector x0 hR)

theorem start_normal (L : H.NormalLeg x0 E.start y) (hy : H.coverReach x0 y E.finish)
    (v : SpaceModel) (hv : inner ℝ E.initial.val v = 0) :
    H.g (H.coverPoint x0 E.start) L.k0
      (mfderiv CutModel STModel H.selectedEnd.ι (R • E.initial.val) v) = 0 := by
  have he (a : ActualEndUnitSphere) : H.coverPoint x0 (E.first a) = H.selectedEnd.ι (R • a.val) :=
    (congrArg Subtype.val (congrFun E.first_proj a)).trans (H.actualSphereChart_val hR a)
  obtain ⟨c,hc,hs⟩ := actualSphereTangentLift hR E.first E.first_cont H.selectedEnd.ι he E.initial
    (actualSphereEnd_differentiable hR E.initial) v hv
  exact E.start_orthogonal L hy hc hs

theorem end_normal (L : H.NormalLeg x0 x E.finish) (hx : H.coverReach x0 E.start x)
    (v : SpaceModel) (hv : inner ℝ E.final.val v = 0) :
    H.g (H.coverPoint x0 E.finish) L.k1
      (mfderiv CutModel STModel (H.flow.eval E.time ∘ H.selectedEnd.ι) (R • E.final.val) v) = 0 := by
  let Z := H.actualCoverOrbitEval x0 E.time ∘ E.last
  have hz : Continuous Z := (H.actualCoverOrbitEval_continuous x0).comp
    (continuous_const.prodMk E.last_cont)
  let f := H.flow.eval E.time ∘ H.selectedEnd.ι
  have he (a : ActualEndUnitSphere) : H.coverPoint x0 (Z a) = f (R • a.val) :=
    congrArg (H.flow.eval E.time)
      ((congrArg Subtype.val (congrFun E.last_proj a)).trans (H.actualSphereChart_val hR a))
  have hd : MDifferentiableAt CutModel STModel f (R • E.final.val) :=
    ((H.metric_stationary E.time).1.contMDiffAt.mdifferentiableAt (by simp)).comp _
      (actualSphereEnd_differentiable hR E.final)
  obtain ⟨c,hc,hs⟩ := actualSphereTangentLift hR Z hz f he E.final hd v hv
  exact E.end_orthogonal L hx hc hs

end ActualFirstConnector
end ClassificationInput
end EMClassification
#print axioms EMClassification.actualSphereJet_mem
#print axioms EMClassification.actualSphereJet_deriv
#print axioms EMClassification.actualSphereVariation_zero
#print axioms EMClassification.actualSphereVariation_cont
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.start_orthogonal
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.end_orthogonal
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.joint_matching
#print axioms EMClassification.ClassificationInput.actualSphereTangentLift
#print axioms EMClassification.ClassificationInput.actualSphereEnd_differentiable
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.start_normal
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.end_normal
