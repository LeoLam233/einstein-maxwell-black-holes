import RAY_ACTUAL_FLIGHT_NORMAL_LEG_R3
import RAY_ACTUAL_PAST_TIME_JET
import GEODESIC_ACTUAL_LIFTED_RADIAL_PIECE_R2
import RAY_ACTUAL_SHOT_FLIGHT_R2
import RAY_ACTUAL_FLIGHT_R2
import GEODESIC_ACTUAL_AFFINE_TIME_SCALE
import RAY_ACTUAL_SHOT_CORE
import RAY_ACTUAL_PAST_DOMAIN_R2


open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section

namespace NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)

theorem flight_split_lifted {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc (0:ℝ) r) :
    ∃ z : actualPathClassCover x0, ∃ w : SpaceTimeModel,
      H.Flight t (phaseScale r⁻¹ L.srcPhase) (H.coverPoint x0 z,w) ∧
      H.Flight (r-t) (H.coverPoint x0 z,w) (phaseScale r⁻¹ L.dstPhase) ∧
      H.coverReach x0 x z ∧ H.coverReach x0 z y ∧ (0 < t → z ≠ x) ∧ (t < r → z ≠ y) := by
  let q := L.D.center
  let a := fun u => geodesicStateScale r⁻¹ (L.arc (r⁻¹*u))
  let c := phaseOut q ∘ a
  have htime : MapsTo (fun u => r⁻¹ * u) (Icc (0:ℝ) r) (Icc 0 1) := by
    intro u hu
    refine ⟨mul_nonneg (inv_nonneg.mpr hr.le) hu.1,?_⟩
    calc
      r⁻¹*u ≤ r⁻¹*r := mul_le_mul_of_nonneg_left hu.2 (inv_nonneg.mpr hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have ha : TrueGeodesicArc L.D.G L.D.O a (Icc (0:ℝ) r) :=
    trueGeodesicArc_scale _ _ _ _ _ _ L.arc_true htime
  have hg (u : ℝ) (hu : u ∈ Icc (0:ℝ) r) : H.GeoAt c u :=
    geoAt_out (L.D.sub (ha u hu).1) (ha u hu).2
  have hstart : c 0 = phaseScale r⁻¹ L.srcPhase := by
    have htarget := L.D.sub (ha 0 (left_mem_Icc.mpr hr.le)).1
    change (L.arc (r⁻¹*0)).1 ∈ (extChartAt STModel q).target at htarget
    change phaseOut q (geodesicStateScale r⁻¹ (L.arc (r⁻¹*0))) = _
    rw [phaseOut_scale_of_target _ _ _ htarget,mul_zero,L.arc_zero]
    change phaseScale r⁻¹ (phaseOut q L.startState) = _
    rw [← L.srcPhase_eq,phaseOut_in _ (L.D.at_source L.src)]
  have hfinish : c r = phaseScale r⁻¹ L.dstPhase := by
    have htarget := L.D.sub (ha r (right_mem_Icc.mpr hr.le)).1
    change (L.arc (r⁻¹*r)).1 ∈ (extChartAt STModel q).target at htarget
    change phaseOut q (geodesicStateScale r⁻¹ (L.arc (r⁻¹*r))) = _
    rw [phaseOut_scale_of_target _ _ _ htarget,inv_mul_cancel₀ hr.ne',L.arc_one]
    change phaseScale r⁻¹ (phaseOut q L.stopState) = _
    rw [← L.dstPhase_eq,phaseOut_in _ (L.D.at_source L.dst)]
  let z := L.lifted (r⁻¹*t)
  have hz : c t = (H.coverPoint x0 z,(c t).2) :=
    Prod.ext (L.physical_eq (htime ht)) rfl
  have hp : H.Flight t (phaseScale r⁻¹ L.srcPhase) (c t) :=
    ⟨ht.1,c,hstart,rfl,fun u hu => hg u ⟨hu.1,hu.2.trans ht.2⟩⟩
  have hq := subFlight_suffix hg ht
  rw [hfinish,hz] at hq
  rw [hz] at hp
  obtain ⟨hx,hy⟩ := L.lifted_between _ (htime ht)
  refine ⟨z,(c t).2,hp,hq,hx,hy,?_,?_⟩
  · intro htr he
    have hEq : r⁻¹*t = 0 :=
      L.lifted_injective (htime ht) (left_mem_Icc.mpr zero_le_one) (he.trans L.lifted_zero.symm)
    exact (mul_pos (inv_pos.mpr hr) htr).ne' hEq
  · intro htr he
    have hEq : r⁻¹*t = 1 :=
      L.lifted_injective (htime ht) (right_mem_Icc.mpr zero_le_one) (he.trans L.lifted_one.symm)
    have hlt : r⁻¹*t < r⁻¹*r := mul_lt_mul_of_pos_left htr (inv_pos.mpr hr)
    rw [inv_mul_cancel₀ hr.ne',hEq] at hlt
    exact (lt_irrefl _ hlt)

end NormalLeg
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.NormalLeg.flight_split_lifted


open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x : actualPathClassCover x0} {R : ℝ} {hR : H.R < R}
    {E : H.ActualSphereRay x0 hR} {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

theorem Shot.start_ne_finish (h : E.Shot x s k f) : x ≠ E.finish := by
  obtain ⟨y,L,hy,_,_,_⟩ := h.front
  intro he
  have hyx : H.coverReach x0 y x := by rw [he]; exact hy
  exact L.distinct (H.coverReach_antisymm x0 L.link hyx)

theorem Shot.split_lifted (h : E.Shot x s k f) {t : ℝ} (ht : t ∈ Icc (0:ℝ) s) :
    ∃ z : actualPathClassCover x0, ∃ w : SpaceTimeModel,
      H.Flight t (H.coverPoint x0 x,k) (H.coverPoint x0 z,w) ∧
      H.Flight (s-t) (H.coverPoint x0 z,w) (H.coverPoint x0 E.finish,E.endTangent) ∧
      H.coverReach x0 x z ∧ H.coverReach x0 z E.finish ∧ (0 < t → z ≠ x) ∧ (t < s → z ≠ E.finish) := by
  induction h generalizing t with
  | @last x L r hr he =>
    have hd : phaseScale r⁻¹ L.dstPhase = (H.coverPoint x0 E.finish,E.endTangent) := by
      refine Prod.ext rfl ?_
      change r⁻¹ • (show SpaceTimeModel from L.k1) = E.endTangent
      rw [he,inv_smul_smul₀ hr.ne']
    obtain ⟨z,w,h₁,h₂,h₃,h₄,ha,h₅⟩ := L.flight_split_lifted hr ht
    rw [hd] at h₂
    exact ⟨z,w,h₁,h₂,h₃,h₄,ha,h₅⟩
  | @cons x y L r s k f tail hr he ih =>
    have hd : phaseScale r⁻¹ L.dstPhase = (H.coverPoint x0 y,k) := by
      refine Prod.ext rfl ?_
      change r⁻¹ • (show SpaceTimeModel from L.k1) = k
      rw [he,inv_smul_smul₀ hr.ne']
    by_cases htr : t ≤ r
    · obtain ⟨z,w,h₁,h₂,h₃,h₄,ha,_⟩ := L.flight_split_lifted hr ⟨ht.1,htr⟩
      rw [hd] at h₂
      have hf := h₂.comp tail.flight
      rw [show r-t+s = s+r-t by ring] at hf
      refine ⟨z,w,h₁,hf,h₃,h₄.trans tail.reach,ha,fun _ hz => ?_⟩
      rw [hz] at h₄
      exact tail.start_ne_finish (H.coverReach_antisymm x0 tail.reach h₄)
    · obtain ⟨z,w,h₁,h₂,h₃,h₄,ha,h₅⟩ :=
        ih (t:=t-r) ⟨sub_nonneg.mpr (le_of_not_ge htr),by linarith only [ht.2]⟩
      have hfl := L.flight_scale hr
      rw [hd] at hfl
      have hc := hfl.comp h₁
      rw [show r+(t-r) = t by ring] at hc
      rw [show s-(t-r) = s+r-t by ring] at h₂
      refine ⟨z,w,hc,h₂,L.link.trans h₃,h₄,?_,fun hh => h₅ (by linarith only [hh])⟩
      intro _ hz
      rw [hz] at h₃
      exact L.distinct (H.coverReach_antisymm x0 L.link h₃)

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.start_ne_finish
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.split_lifted


open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)}

theorem GeoAt.affine_scale {t r : ℝ} {c : ℝ → M × SpaceTimeModel}
    (h : H.GeoAt c (r*t)) :
    H.GeoAt (fun a => phaseScale r (c (r*a))) t := by
  refine ⟨h.cont.comp (f:=fun a : ℝ => r*a) (continuousAt_const.mul continuousAt_id),?_⟩
  intro p hp
  have hd := h.read p hp
  have ht' : HasDerivAt (fun a : ℝ => r*a) r t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul r
  have hb := hd.scomp t ht'
  have hc := (geodesicStateScale r).hasFDerivAt.comp_hasDerivAt t hb
  rw [← geodesicField_stateScale] at hc
  have he (a : ℝ) : phaseIn p (phaseScale r (c (r*a))) =
      geodesicStateScale r (phaseIn p (c (r*a))) := phaseScale_read _ _ _
  have hfun : (phaseIn p ∘ (fun a : ℝ => phaseScale r (c (r*a)))) =
      (fun a : ℝ => geodesicStateScale r (phaseIn p (c (r*a)))) := funext he
  rw [hfun,he t]
  exact hc

theorem Flight.affine_scale {s r : ℝ} {u v : M × SpaceTimeModel}
    (h : H.Flight s u v) (hr : 0 < r) :
    H.Flight (s/r) (phaseScale r u) (phaseScale r v) := by
  obtain ⟨hs,c,h₀,h₁,hc⟩ := h
  have he : r*(s/r) = s := by field_simp [hr.ne']
  refine ⟨div_nonneg hs hr.le,fun t => phaseScale r (c (r*t)),?_,?_,?_⟩
  · change phaseScale r (c (r*0)) = _
    rw [mul_zero,h₀]
  · change phaseScale r (c (r*(s/r))) = _
    rw [he,h₁]
  · intro t ht
    exact (hc _ ⟨mul_nonneg hr.le ht.1,he ▸ mul_le_mul_of_nonneg_left ht.2 hr.le⟩).affine_scale

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.GeoAt.affine_scale
#print axioms EMClassification.ClassificationInput.Flight.affine_scale


open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section
namespace ActualSphereRay

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} {R : ℝ} {hR : H.R < R}
    {E F : H.ActualSphereRay x0 hR}

theorem other_finish_eq (ht : F.time = E.time) :
    F.finish = H.actualCoverOrbitEval x0 E.time (E.last F.final) := by
  apply H.cover_injective x0
  rw [F.finish_proj,ht,H.actualCoverOrbitEval_projection]
  change H.actualCoverOrbitClock (H.actualSphereChart hR F.final) E.time = _
  rw [show actualPathClassProjection x0 (E.last F.final) =
    H.actualSphereChart hR F.final from congrFun E.last_proj F.final]

theorem Shot.matches_incoming {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}
    (h : F.Shot y s k f) (L : H.NormalLeg x0 x y)
    (hx : H.coverReach x0 E.start x) (ht : F.time = E.time) :
    ∃ b : ℝ, 0 < b ∧ k = b • (show SpaceTimeModel from L.k1) := by
  obtain ⟨z,K,hz,r,hr,he⟩ := h.front
  rw [other_finish_eq ht] at hz
  obtain ⟨c,hc,hc'⟩ := E.matching_other_sphere L K hx F.final hz
  have he' : (show SpaceTimeModel from K.k0) = c • (show SpaceTimeModel from L.k1) := hc'
  exact ⟨r*c,mul_pos hr hc, by rw [he,he',smul_smul]⟩

theorem Shot.same_direction {s t : ℝ} {k l : SpaceTimeModel} {f g : PhaseMap M}
    (h : E.Shot y s k f) (h' : F.Shot y t l g)
    (L : H.NormalLeg x0 x y) (hx : H.coverReach x0 E.start x) (ht : F.time = E.time) :
    ∃ r : ℝ, 0 < r ∧ l = r • k := by
  obtain ⟨a,ha,he⟩ := (Shot.matches_incoming (E:=E) h L hx rfl)
  obtain ⟨b,hb,hf⟩ := (Shot.matches_incoming (E:=E) h' L hx ht)
  refine ⟨b*a⁻¹,mul_pos hb (inv_pos.mpr ha),?_⟩
  rw [he,hf,← smul_smul,inv_smul_smul₀ ha.ne']

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.other_finish_eq
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.matches_incoming
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.same_direction


open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section
namespace ActualSphereRay

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x : actualPathClassCover x0} {R : ℝ} {hR : H.R < R}
    (E : H.ActualSphereRay x0 hR)

/-- Rebase at an actual shorter point, preserving the very same sphere
label, time translation and terminal null normalization. -/
def rebase (hc : IsClosed (H.closedTube R)) (hx : H.coverReach x0 E.start x)
    (hf : H.coverReach x0 x E.finish) (hne : x ≠ E.finish) : H.ActualSphereRay x0 hR where
  start := x
  last := E.last
  last_cont := E.last_cont
  last_proj := E.last_proj
  final := E.final
  time := E.time
  external := E.no_tube hc hx hf hne
  link := hf
  achronal := fun v h => E.achronal v ((H.actualCover_pushup x0 hx).2 _ h)

theorem rebase_finish (hc : IsClosed (H.closedTube R)) (hx : H.coverReach x0 E.start x)
    (hf : H.coverReach x0 x E.finish) (hne : x ≠ E.finish) :
    (E.rebase hc hx hf hne).finish = E.finish := rfl

theorem rebase_endTangent (hc : IsClosed (H.closedTube R)) (hx : H.coverReach x0 E.start x)
    (hf : H.coverReach x0 x E.finish) (hne : x ≠ E.finish) :
    (E.rebase hc hx hf hne).endTangent = E.endTangent := rfl

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.rebase
#print axioms EMClassification.ClassificationInput.ActualSphereRay.rebase_finish
#print axioms EMClassification.ClassificationInput.ActualSphereRay.rebase_endTangent


open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x : actualPathClassCover x0} {R : ℝ} {hR : H.R < R}
    {E : H.ActualSphereRay x0 hR} {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

theorem Shot.shorter_pastPhase (h : E.Shot x s k f) (hx : H.coverReach x0 E.start x)
    (hc : IsClosed (H.closedTube R)) {t : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    let phase := (H.coverPoint x0 E.finish,E.endTangent)
    (t,phase) ∈ H.pastFlightDomain ∧ (H.pastPhase (t,phase)).1 ∈ H.raySheet hR E.time := by
  obtain ⟨z,w,_,hflight,hxz,hzf,_,hne⟩ :=
    h.split_lifted (t:=s-t) ⟨sub_nonneg.mpr hts,sub_le_self _ ht.le⟩
  rw [sub_sub_cancel] at hflight
  refine ⟨⟨_,hflight⟩,?_⟩
  have hphase := pastPhase_eq (a:=(t,(H.coverPoint x0 E.finish,E.endTangent))) hflight
  rw [hphase]
  exact E.shorter hc (hx.trans hxz) hzf (hne (sub_lt_self _ ht))

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.shorter_pastPhase


open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x : actualPathClassCover x0} {R : ℝ} {hR : H.R < R}
    {E F : H.ActualSphereRay x0 hR} {s t : ℝ} {k l : SpaceTimeModel}
    {f g : PhaseMap M}

theorem finish_in_closedTube (E : H.ActualSphereRay x0 hR) :
    actualPathClassProjection x0 E.finish ∈ H.closedTube R := by
  rw [E.finish_proj]
  exact ⟨(E.time,H.sphereLabel hR E.final),(H.actualSphereRadius_eq hR E.final).symm.le,rfl⟩

theorem starts_from_common_prefix_finish_eq
    (hE : E.Shot x s k f) (hF : F.Shot x t l g)
    {y : actualPathClassCover x0} (L : H.NormalLeg x0 y x)
    (hx : H.coverReach x0 E.start y) (hFstart : H.coverReach x0 F.start x)
    (ht : F.time = E.time) (hc : IsClosed (H.closedTube R)) :
    E.finish = F.finish := by
  obtain ⟨r,hr,hl⟩ := hE.same_direction hF L hx ht
  have hEstart := hx.trans L.link
  have he := hE.flight.affine_scale hr
  have he0 : phaseScale r (H.coverPoint x0 x,k) = (H.coverPoint x0 x,l) :=
    Prod.ext rfl hl.symm
  rw [he0] at he
  have htE : ¬ s/r < t := by
    intro hlt
    obtain ⟨z,w,hprefix,_,hz₁,hz₂,_,hz₃⟩ :=
      hF.split_lifted ⟨div_nonneg hE.pos.le hr.le,hlt.le⟩
    have hp : H.coverPoint x0 E.finish = H.coverPoint x0 z := congrArg Prod.fst (he.right hprefix)
    have hpr : actualPathClassProjection x0 E.finish = actualPathClassProjection x0 z :=
      Subtype.ext hp
    exact F.no_tube hc (hFstart.trans hz₁) hz₂ (hz₃ hlt) (hpr ▸ E.finish_in_closedTube)
  have htF : ¬ t < s/r := by
    intro hlt
    have hrt : r*t < s := by
      have h' := (lt_div_iff₀ hr).mp hlt
      rwa [mul_comm t r] at h'
    obtain ⟨z,w,hprefix,_,hz₁,hz₂,_,hz₃⟩ :=
      hE.split_lifted ⟨mul_nonneg hr.le hF.pos.le,hrt.le⟩
    have hp := hprefix.affine_scale hr
    have hdiv : (r*t)/r = t := by field_simp [hr.ne']
    rw [he0,hdiv] at hp
    have hpx : H.coverPoint x0 F.finish = H.coverPoint x0 z := congrArg Prod.fst (hF.flight.right hp)
    have hpr : actualPathClassProjection x0 F.finish = actualPathClassProjection x0 z :=
      Subtype.ext hpx
    exact E.no_tube hc (hEstart.trans hz₁) hz₂ (hz₃ hrt) (hpr ▸ F.finish_in_closedTube)
  have ht' : s/r = t := le_antisymm (le_of_not_gt htF) (le_of_not_gt htE)
  rw [ht'] at he
  exact H.cover_injective x0 (Subtype.ext (congrArg Prod.fst (he.right hF.flight)))

theorem terminal_label_injective {t : ℝ} :
    Injective (H.sphereAt hR t) := by
  intro a b h
  have hp := congrArg (H.flow.eval (-t) ∘ Subtype.val) h
  change H.flow.eval (-t) (H.flow.eval t (H.actualSphereChart hR a).val) =
    H.flow.eval (-t) (H.flow.eval t (H.actualSphereChart hR b).val) at hp
  simp only [← H.flow.add,neg_add_cancel,H.flow.zero] at hp
  exact H.actualSphereChart_injective hR (Subtype.ext hp)

theorem starts_from_common_prefix_label_eq
    (hE : E.Shot x s k f) (hF : F.Shot x t l g)
    {y : actualPathClassCover x0} (L : H.NormalLeg x0 y x)
    (hx : H.coverReach x0 E.start y) (hFstart : H.coverReach x0 F.start x)
    (ht : F.time = E.time) (hc : IsClosed (H.closedTube R)) :
    E.final = F.final := by
  have h := congrArg (actualPathClassProjection x0)
    (starts_from_common_prefix_finish_eq hE hF L hx hFstart ht hc)
  rw [E.finish_proj,F.finish_proj,ht] at h
  exact terminal_label_injective h

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.finish_in_closedTube
#print axioms EMClassification.ClassificationInput.ActualSphereRay.starts_from_common_prefix_finish_eq
#print axioms EMClassification.ClassificationInput.ActualSphereRay.terminal_label_injective
#print axioms EMClassification.ClassificationInput.ActualSphereRay.starts_from_common_prefix_label_eq
