import GEODESIC_ACTUAL_SHORTCUT_R3
import GEODESIC_ACTUAL_SCREEN_ARRIVAL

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
namespace ActualFirstConnector

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} (E : H.ActualFirstConnector x0 hR)


theorem null_prefix (h : H.nullChain x0 x y) : H.coverReach x0 x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih =>
    obtain ⟨L,_⟩ := e
    exact Relation.ReflTransGen.trans ih L.link

theorem pass_arc (L : H.NormalLeg x0 x y) (hn : L.world = 0)
    (h : E.ScreenArrival x L.k0) : E.ScreenArrival y L.k1 := by
  obtain ⟨X,Y,W,Z,c,d,hs,hc,hd,h₁,h₂,hp⟩ := h
  obtain ⟨U,V,hu,hv,hU,hV,hS,hT⟩ := L.transport_screen hs
  obtain ⟨hu',hv',hg⟩ := NormalLeg.shifted_trials hn hU hV hu hv hS 0 0
  let k : SpaceTimeModel := L.k1
  have hshift (a : SpaceTimeModel) : a + (0:ℝ) • k = a := by rw [zero_smul,add_zero]
  rw [hshift] at hu' hv'
  let α := H.g (H.coverPoint x0 x) L.k0 W + L.gain (L.shift U 0)
  let β := H.g (H.coverPoint x0 x) L.k0 Z + L.gain (L.shift V 0)
  have hpos : 0 < α + β := by unfold α β; linarith only [hp,hg]
  obtain ⟨W',c',hc',ha⟩ := prescribe_pairing L (L.dstRead (U 1)) (α - (α+β)/4)
  obtain ⟨Z',d',hd',hb⟩ := prescribe_pairing L (L.dstRead (V 1)) (β - (α+β)/4)
  have ha' : H.g (H.coverPoint x0 y) L.k1 W' < α := ha.trans_lt (sub_lt_self _ (div_pos hpos (by norm_num)))
  have hb' : H.g (H.coverPoint x0 y) L.k1 Z' < β := hb.trans_lt (sub_lt_self _ (div_pos hpos (by norm_num)))
  refine ⟨_,_,W',Z',c',d',hT,hc',hd',h₁.extend (hu'.shortcut hn hc hc' ha'),
    h₂.extend (hv'.shortcut hn hd hd' hb'),?_⟩
  rw [ha,hb]
  linarith only [hpos]

theorem arrive_before (h : H.GoodSphere R) (chain : H.nullChain x0 E.start x) :
    ∀ {z} (L : H.NormalLeg x0 x z), H.coverReach x0 z E.finish → E.ScreenArrival x L.k0 := by
  induction chain with
  | refl => exact fun L hz => E.start_arrival h L hz
  | @tail u v hu hedge ih =>
    intro z K hz
    obtain ⟨L,hn⟩ := hedge
    obtain ⟨r,hr,he⟩ := E.joint_matching L K (null_prefix hu) hz
    have hv := ih L (Relation.ReflTransGen.trans K.link hz)
    apply E.scale_arrival (E.pass_arc L hn hv) hr
    exact he

theorem no_final_arc (h : H.GoodSphere R)
    (chain : H.nullChain x0 E.start x) (L : H.NormalLeg x0 x E.finish) (hn : L.world = 0) :
    False := by
  have hx := null_prefix chain
  obtain ⟨X,Y,W,Z,c,d,hs,hc,hd,h₁,h₂,hp⟩ := E.arrive_before h chain L Relation.ReflTransGen.refl
  obtain ⟨U,V,hu,hv,hU,hV,hS,hT⟩ := L.transport_screen hs
  obtain ⟨r,W',c',hc',hr,hw⟩ := E.final_representative h L hx _ hT.kX hT.XX
  obtain ⟨s,Z',d',hd',hs',hz⟩ := E.final_representative h L hx _ hT.kY hT.YY
  obtain ⟨hu',hv',hg⟩ := NormalLeg.shifted_trials hn hU hV hu hv hS r s
  by_cases ha : H.g (H.coverPoint x0 E.finish) L.k1 W' <
      H.g (H.coverPoint x0 x) L.k0 W + L.gain (L.shift U r)
  · exact h₁.no_exit hr (hu'.shortcut hn hc hc' ha)
  exact h₂.no_exit hs' (hv'.shortcut hn hd hd' (by linarith only [hp,hg,hw,hz,ha]))

include E in
theorem impossible (h : H.GoodSphere R) : False := by
  have he := E.light_chain
  cases he with
  | single hedge =>
    obtain ⟨L,hn⟩ := hedge
    exact E.no_final_arc h Relation.ReflTransGen.refl L hn
  | tail hpre hedge =>
    obtain ⟨L,hn⟩ := hedge
    exact E.no_final_arc h hpre.to_reflTransGen L hn

end ActualFirstConnector

/-- C30R, §A large sphere and simple connectivity. The genuine
standard DOC, for every input with the published hypotheses. -/
theorem actualOutside_simplyConnected (H : ClassificationInput (M:=M) (S:=S)) :
    SimplyConnectedSpace H.outside := by
  by_contra hns
  obtain ⟨R,hR⟩ := H.goodSphere_eventually.exists
  let e : SpaceModel := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he : e ∈ ActualEndUnitSphere := by
    rw [ActualEndUnitSphere,Metric.mem_sphere,dist_zero_right]
    simp only [e,PiLp.norm_single,Real.norm_eq_abs,abs_one]
  obtain ⟨E⟩ := H.actualFirstConnector_exists hR.far ⟨e,he⟩ hns
  exact E.impossible hR

end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.null_prefix
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.pass_arc
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.arrive_before
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.no_final_arc
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.impossible
#print axioms EMClassification.ClassificationInput.actualOutside_simplyConnected
