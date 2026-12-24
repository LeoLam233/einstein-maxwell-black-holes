import RAY_ACTUAL_SPHERE_BOUNDARY
import GEODESIC_ACTUAL_CONNECTOR_CROSSINGS_R2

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
variable (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside) {R : ℝ}

theorem actualCover_lift_reach_back {x y : H.outside}
    (h : CausalIn H.g H.timeDirection H.outside x y) :
    ∀ b : actualPathClassCover x0, actualPathClassProjection x0 b = y →
    ∃ a : actualPathClassCover x0, actualPathClassProjection x0 a = x ∧ H.coverReach x0 a b := by
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let _ : PathConnectedSpace H.outside := H.actualExterior_pathConnected
  let p := actualPathClassProjection x0
  have hp : IsCoveringMap p := actualPathCoverProjection_isCoveringMap x0
  change Relation.ReflTransGen (CausalPieceIn H.g H.timeDirection H.outside) x y at h
  induction h with
  | refl => exact fun b hb => ⟨b,hb,Relation.ReflTransGen.refl⟩
  | @tail u v _ e ih =>
    intro b hb
    obtain ⟨c,h₀,h₁,hm,hc,hv⟩ := e
    obtain ⟨d,hd,h',he⟩ := actualCover_real_lift p hp hc hm (right_mem_Icc.mpr zero_le_one)
      b ((congrArg Subtype.val hb).trans h₁.symm)
    have hd0 : p (d 0) = u :=
      Subtype.ext ((he (left_mem_Icc.mpr zero_le_one)).symm.trans h₀)
    obtain ⟨a,ha,hj⟩ := ih _ hd0
    exact ⟨a,ha,Relation.ReflTransGen.tail hj ⟨c,d,rfl,hd,h'.continuousOn,he,hc,hv⟩⟩

def rayRegion (R : ℝ) : Set M :=
  chronoFuture H.g H.timeDirection H.saturatedEnd \ Subtype.val '' H.closedTube R

def raySheet (hR : H.R < R) (t : ℝ) : Set M := H.rayRegion R ∩ frontier (H.spherePast hR t)

structure ActualSphereRay (hR : H.R < R) where
  start : actualPathClassCover x0
  last : ActualEndUnitSphere → actualPathClassCover x0
  last_cont : Continuous last
  last_proj : actualPathClassProjection x0 ∘ last = H.actualSphereChart hR
  final : ActualEndUnitSphere
  time : ℝ
  external : actualPathClassProjection x0 start ∉ H.closedTube R
  link : H.coverReach x0 start (H.actualCoverOrbitEval x0 time (last final))
  achronal : ∀ v, ¬ H.coverStrict x0 start (H.actualCoverOrbitEval x0 time (last v))

theorem actualSphereRay_exists {hR : H.R < R} {t : ℝ} {p : M} (h : p ∈ H.raySheet hR t) :
    ∃ E : H.ActualSphereRay x0 hR, H.coverPoint x0 E.start = p ∧ E.time = t := by
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let _ : PathConnectedSpace H.outside := H.actualExterior_pathConnected
  obtain ⟨x,hx,⟨a,hj⟩,hn⟩ := H.spherePast_frontier h.2 h.1.1
  obtain ⟨u,hu⟩ := actualPathCoverProjection_surjective x0 (H.actualSphereChart hR a)
  obtain ⟨L,hL,_,_⟩ := H.actualSphere_lifts x0 hR a
  let i := (⟨u,hu⟩ : {z : actualPathClassCover x0 // actualPathClassProjection x0 z = H.actualSphereChart hR a})
  have he (v : ActualEndUnitSphere) :
      actualPathClassProjection x0 (H.actualCoverOrbitEval x0 t (L i v)) = H.sphereAt hR t v := by
    rw [H.actualCoverOrbitEval_projection]
    exact congrArg (fun z => H.actualCoverOrbitClock z t) (congrFun (hL i).2.1 v)
  obtain ⟨b,hb,hj'⟩ := H.actualCover_lift_reach_back x0 hj _ (he a)
  have hp : H.coverPoint x0 b = p := (congrArg Subtype.val hb).trans hx
  have hout : actualPathClassProjection x0 b ∉ H.closedTube R :=
    fun h' => h.1.2 ⟨_,h',hp⟩
  have hno (v : ActualEndUnitSphere) :
      ¬ H.coverStrict x0 b (H.actualCoverOrbitEval x0 t (L i v)) := by
    intro hs
    have h' := actualCoverProjectedChronological_forget H.g H.timeDirection H.outside
      (actualPathClassProjection x0) hs
    rw [hb,he v] at h'
    exact hn v h'
  exact ⟨⟨b,L i,(hL i).1,(hL i).2.1,a,t,hout,hj',hno⟩,hp,rfl⟩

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

def finish := H.actualCoverOrbitEval x0 E.time (E.last E.final)

theorem finish_proj : actualPathClassProjection x0 E.finish = H.sphereAt hR E.time E.final := by
  rw [finish,H.actualCoverOrbitEval_projection]
  exact congrArg (fun z => H.actualCoverOrbitClock z E.time) (congrFun E.last_proj E.final)

theorem distinct : E.start ≠ E.finish := by
  intro h
  apply E.external
  rw [h,E.finish_proj]
  exact ⟨(E.time,H.sphereLabel hR E.final),(H.actualSphereRadius_eq hR E.final).symm.le,rfl⟩

theorem last_point (u : ActualEndUnitSphere) :
    actualPathClassProjection x0 (E.last u) ∈ H.cutInExterior ∧
    (actualPathClassProjection x0 (E.last u)).val ∈ endTail H.selectedEnd.ι H.R := by
  have h : actualPathClassProjection x0 (E.last u) = H.actualSphereChart hR u :=
    congrFun E.last_proj u
  rw [h]
  exact ⟨(H.actualTailCut ⟨R • u.val,lt_of_lt_of_eq hR (H.actualSphereRadius_eq hR u).symm⟩).property,
    ⟨R • u.val,lt_of_lt_of_eq hR (H.actualSphereRadius_eq hR u).symm,(H.actualSphereChart_val hR u).symm⟩⟩

theorem last_tube (t : ℝ) (u : ActualEndUnitSphere) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let J := ActualCoverProjectedReach H.g H.timeDirection H.outside (actualPathClassProjection x0)
    let y := H.actualCoverOrbitEval x0 t (E.last u)
    J E.start y → J y E.finish → t = E.time ∧ y = E.finish := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro hj hk
  have ht := H.actualCover_cut_time x0 (E.last_point u).1 (E.last_point E.final).1
    (E.last_point E.final).2 t E.time
  rcases ht hk with h|⟨h,he⟩
  · have hc := H.actualCover_line_strict x0 (E.last u) (E.last_point u).2 h
    exact False.elim (E.achronal u ((H.actualCover_pushup x0 hj).2 _ hc))
  · subst t
    exact ⟨rfl,congrArg (H.actualCoverOrbitEval x0 E.time) he⟩

theorem no_strict_link :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let J := ActualCoverProjectedReach H.g H.timeDirection H.outside (actualPathClassProjection x0)
    let C := ActualCoverProjectedChronological H.g H.timeDirection H.outside (actualPathClassProjection x0)
    ∀ ⦃x y⦄, J E.start x → J y E.finish → ¬ C x y := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro x y hax hyb h
  exact E.achronal E.final
    ((H.actualCover_pushup x0 hax).2 _ ((H.actualCover_pushup x0 hyb).1 _ h))

theorem light_chain :
    Relation.TransGen (fun x y => ∃ L : H.NormalLeg x0 x y, L.world = 0)
      E.start E.finish := by
  have h := nullChain_of_achronal (H.normalChain_reach x0 E.link)
    (E.achronal E.final)
  have make {a b : actualPathClassCover x0} (r : actualPathClassCover x0 → actualPathClassCover x0 → Prop)
      (s : Relation.ReflTransGen r a b) (hne : a ≠ b) : Relation.TransGen r a b := by
    induction s with
    | refl => exact False.elim (hne rfl)
    | @tail i j _ e ih =>
      by_cases h' : a = i
      · exact Relation.TransGen.single (h'.symm ▸ e)
      exact Relation.TransGen.tail (ih h') e
  exact make _ h E.distinct

theorem avoids_last_interior {T U : Set (actualPathClassCover x0)}
    (hT : IsClosed T) (hU : IsOpen U) (hsub : U ⊆ T)
    (hboundary : ∀ z ∈ T, z ∉ U → ∃ (t : ℝ) (u : ActualEndUnitSphere),
      H.actualCoverOrbitEval x0 t (E.last u) = z)
    (ho : E.start ∉ T)
    (h₁ : H.coverReach x0 E.start x) (h₂ : H.coverReach x0 x E.finish) (hne : x ≠ E.finish) :
    x ∉ U := by
  intro h
  obtain ⟨K,hK,ha,hx,hKj⟩ := H.coverReach_bridge x0 h₁
  obtain ⟨z,hz,ht,hu⟩ := actual_closed_barrier hK hT hU hsub ⟨x,hx,h⟩ ⟨E.start,ha,ho⟩
  obtain ⟨t,u,rfl⟩ := hboundary z ht hu
  obtain ⟨hl,hr⟩ := hKj _ hz
  have he := (E.last_tube t u hl (Relation.ReflTransGen.trans hr h₂)).2
  rw [he] at hr
  exact hne (H.coverReach_antisymm x0 h₂ hr)

theorem outside_last (D : H.TailSheet x0 hR E.last)
    (hc : IsClosed (H.closedTube R))
    (h₁ : H.coverReach x0 E.start x) (h₂ : H.coverReach x0 x E.finish) (hne : x ≠ E.finish) :
    x ∉ D.openSide := by
  refine E.avoids_last_interior (D.closed hc) D.opened D.side_sub D.rim ?_ h₁ h₂ hne
  rintro ⟨a,ha,he⟩
  exact E.external ⟨a,ha,(congrFun D.proj a).symm.trans (congrArg (actualPathClassProjection x0) he)⟩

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
    exact E.achronal a ((H.actualCover_pushup x0 hx).2 _ h)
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

theorem final_radial_pos (L : H.NormalLeg x0 x E.finish) (hx : H.coverReach x0 E.start x)
    (hc : IsClosed (H.closedTube R)) (hf : H.TailFloor (R • E.final.val)) :
    0 < H.g (H.coverPoint x0 E.finish) L.k1 (H.tailSpatial E.time (R • E.final.val) E.final.val) := by
  obtain ⟨D⟩ := H.tailSheet_exists x0 hR E.last E.last_cont E.last_proj
  have hn := L.null_of_achronal (E.no_strict_link hx Relation.ReflTransGen.refl)
  have h1 := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hq : L.lifted 1 = D.eval (E.time,H.sphereLabel hR E.final) := by
    rw [D.boundary]
    exact L.lifted_one
  have havoid (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : L.lifted s ∉ D.openSide := by
    obtain ⟨hl,hr⟩ := L.lifted_between s (Ioo_subset_Icc_self hs)
    refine E.outside_last D hc (Relation.ReflTransGen.trans hx hl) hr ?_
    exact fun h => hs.2.ne (L.lifted_injective (Ioo_subset_Icc_self hs) h1
      (h.trans L.lifted_one.symm))
  have hp : L.physical 1 = H.coverPoint x0 E.finish :=
    (L.physical_eq h1).trans (congrArg (H.coverPoint x0) L.lifted_one)
  have hpair (w : SpaceModel) :
      H.g (L.physical 1) (velocity L.physical 1) (H.tailSpatial E.time (R • E.final.val) w) =
      H.g (H.coverPoint x0 E.finish) L.k1 (H.tailSpatial E.time (R • E.final.val) w) :=
    congrArg₂ (fun (z : M) (k : SpaceTimeModel) =>
      H.g z k (H.tailSpatial E.time (R • E.final.val) w)) hp L.velocity_one
  apply lt_of_lt_of_eq _ (hpair _)
  refine (D.crossing L hn E.final E.time 1 h1 hq hf havoid ?_).2 rfl
  exact fun w hw => (hpair w).trans (E.end_normal L hx w hw)

end ActualSphereRay
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.actualCover_lift_reach_back
#print axioms EMClassification.ClassificationInput.actualSphereRay_exists
#print axioms EMClassification.ClassificationInput.ActualSphereRay.finish_proj
#print axioms EMClassification.ClassificationInput.ActualSphereRay.distinct
#print axioms EMClassification.ClassificationInput.ActualSphereRay.last_point
#print axioms EMClassification.ClassificationInput.ActualSphereRay.last_tube
#print axioms EMClassification.ClassificationInput.ActualSphereRay.no_strict_link
#print axioms EMClassification.ClassificationInput.ActualSphereRay.light_chain
#print axioms EMClassification.ClassificationInput.ActualSphereRay.avoids_last_interior
#print axioms EMClassification.ClassificationInput.ActualSphereRay.outside_last
#print axioms EMClassification.ClassificationInput.ActualSphereRay.end_orthogonal
#print axioms EMClassification.ClassificationInput.ActualSphereRay.joint_matching
#print axioms EMClassification.ClassificationInput.ActualSphereRay.end_normal
#print axioms EMClassification.ClassificationInput.ActualSphereRay.final_radial_pos
