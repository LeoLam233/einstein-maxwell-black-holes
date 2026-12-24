import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.NormNum

open Set Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

abbrev ActualEndUnitSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev ActualStereoPlane := EuclideanSpace ℝ (Fin 2)

variable {Y X Z : Type*} [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace Z]

/-- A full Euclidean chart lifts by the genuine homotopy lifting theorem. -/
theorem actualCover_chart_lift
    (p : Y → X) (hp : IsCoveringMap p) (f : Z → X) (hf : Continuous f)
    (e : OpenPartialHomeomorph Z ActualStereoPlane) (he : e.target = univ)
    (a : Z) (ha : a ∈ e.source) (u : Y) (hu : p u = f a) :
    ∃ g : Z → Y, ContinuousOn g e.source ∧ EqOn (p ∘ g) f e.source ∧ g a = u := by
  have hc : Continuous e.symm := continuousOn_univ.mp (he ▸ e.continuousOn_symm)
  let F : C(ActualStereoPlane, X) := ⟨f ∘ e.symm, hf.comp hc⟩
  have hF : p u = F (e a) := by
    change p u = f (e.symm (e a))
    rw [e.left_inv ha,hu]
  obtain ⟨G,⟨hGu,hG⟩,_⟩ := hp.existsUnique_continuousMap_lifts F (e a) u hF
  refine ⟨G ∘ e,G.continuous.comp_continuousOn e.continuousOn,?_,hGu⟩
  intro z hz
  have h := congrFun hG (e z)
  change p (G (e z)) = f (e.symm (e z)) at h
  rwa [e.left_inv hz] at h

theorem actualCover_chart_pair_lift
    (p : Y → X) (hp : IsCoveringMap p) (f : Z → X) (hf : Continuous f)
    (e d : OpenPartialHomeomorph Z ActualStereoPlane)
    (he : e.target = univ) (hd : d.target = univ)
    (hcover : ∀ z, z ∈ e.source ∨ z ∈ d.source)
    (hconn : IsConnected (e.source ∩ d.source))
    (a : Z) (ha : a ∈ e.source) (u : Y) (hu : p u = f a) :
    ∃ g : Z → Y, Continuous g ∧ p ∘ g = f ∧ g a = u := by
  classical
  obtain ⟨g,hg,hpg,hgu⟩ := actualCover_chart_lift p hp f hf e he a ha u hu
  obtain ⟨b,hb⟩ := hconn.nonempty
  obtain ⟨h,hh,hph,hhb⟩ := actualCover_chart_lift p hp f hf d hd b hb.2 (g b) (hpg hb.1)
  have heq : EqOn g h (e.source ∩ d.source) :=
    hp.eqOn_of_comp_eqOn hconn.isPreconnected (hg.mono inter_subset_left)
      (hh.mono inter_subset_right) (fun _ hz => (hpg hz.1).trans (hph hz.2).symm) hb hhb.symm
  let G : Z → Y := fun z => if z ∈ e.source then g z else h z
  have hGe : EqOn G g e.source := fun _ hz => ite_eq_left hz
  have hGd : EqOn G h d.source := by
    intro z hz
    by_cases hc : z ∈ e.source
    · exact (hGe hc).trans (heq ⟨hc,hz⟩)
    · exact ite_eq_right hc
  refine ⟨G,continuous_iff_continuousAt.mpr ?_,?_,(hGe ha).trans hgu⟩
  · intro z
    rcases hcover z with hz | hz
    · exact (hg.congr hGe).continuousAt (e.open_source.mem_nhds hz)
    · exact (hh.congr hGd).continuousAt (d.open_source.mem_nhds hz)
  · funext z
    rcases hcover z with hz | hz
    · exact (congrArg p (hGe hz)).trans (hpg hz)
    · exact (congrArg p (hGd hz)).trans (hph hz)

/-- The overlap of opposite stereographic charts is a genuine punctured plane. -/
theorem actualCover_stereo_overlap
    (e : OpenPartialHomeomorph Z ActualStereoPlane) (he : e.target = univ)
    (a : Z) (ha : a ∈ e.source) :
    IsConnected (e.source ∩ {a}ᶜ) := by
  have hr : 1 < Module.rank ℝ ActualStereoPlane := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  have hc : Continuous e.symm := continuousOn_univ.mp (he ▸ e.continuousOn_symm)
  have hs : e.symm '' {e a}ᶜ = e.source ∩ {a}ᶜ := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hwt : w ∈ e.target := he.symm ▸ mem_univ w
      refine ⟨e.map_target hwt,?_⟩
      intro h
      exact hw ((e.right_inv hwt).symm.trans (congrArg e (show e.symm w = a from h)))
    · rintro ⟨hz,hza⟩
      exact ⟨e z,fun h => hza (e.injOn hz ha h),e.left_inv hz⟩
  rw [←hs]
  exact (isConnected_compl_singleton_of_one_lt_rank hr (e a)).image e.symm hc.continuousOn

/-- Full lift with prescribed sheet over *any* point of the end sphere. -/
theorem actualCover_unit_sphere_lift
    (p : Y → X) (hp : IsCoveringMap p)
    (f : ActualEndUnitSphere → X) (hf : Continuous f)
    (a : ActualEndUnitSphere) (u : Y) (hu : p u = f a) :
    ∃ g : ActualEndUnitSphere → Y, Continuous g ∧ p ∘ g = f ∧ g a = u := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hne : a ≠ -a := by
    intro h
    have hx : a.val = -a.val := congrArg Subtype.val h
    have h0 : (2 : ℝ) • a.val = 0 := by rw [two_smul]; exact (congrArg (fun x => x + a.val) hx).trans (neg_add_cancel a.val)
    have hval : a.val = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
    have ha : ‖a.val‖ = 1 := norm_eq_of_mem_sphere a
    simp [hval] at ha
  let e := stereographic' 2 (-a)
  let d := stereographic' 2 a
  have he : e.source = {-a}ᶜ := stereographic'_source (-a)
  have hd : d.source = {a}ᶜ := stereographic'_source a
  have ha : a ∈ e.source := by rw [he]; exact hne
  apply actualCover_chart_pair_lift p hp f hf e d (stereographic'_target (-a))
    (stereographic'_target a) _ _ a ha u hu
  · intro z
    rw [he,hd]
    by_cases hz : z = a
    · exact Or.inl (show z ≠ -a from fun h => hne (hz.symm.trans h))
    · exact Or.inr hz
  · rw [hd]
    exact actualCover_stereo_overlap e (stereographic'_target (-a)) a ha


/-- Distinct lifts of an embedded coordinate sphere have disjoint compact images. -/
theorem actualCover_lifted_spheres_separate
    (p : Y → X) (hp : IsCoveringMap p)
    (f : ActualEndUnitSphere → X) (hf : Injective f)
    (g h : ActualEndUnitSphere → Y) (hg : Continuous g) (hh : Continuous h)
    (hpg : p ∘ g = f) (hph : p ∘ h = f)
    (a : ActualEndUnitSphere) (hne : g a ≠ h a) :
    IsCompact (range g) ∧ IsCompact (range h) ∧ Disjoint (range g) (range h) := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  let _ : PreconnectedSpace ActualEndUnitSphere :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere hr 0 1)
  let _ : CompactSpace ActualEndUnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  refine ⟨isCompact_range hg,isCompact_range hh,Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  have hxy : y = x := hf ((congrFun hph y).symm.trans
    ((congrArg p he).trans (congrFun hpg x)))
  subst y
  exact hne (congrFun (hp.eq_of_comp_eq hg hh (hpg.trans hph.symm) x he.symm) a)

end
end EMClassification
#print axioms EMClassification.actualCover_chart_lift
#print axioms EMClassification.actualCover_chart_pair_lift
#print axioms EMClassification.actualCover_stereo_overlap
#print axioms EMClassification.actualCover_unit_sphere_lift
#print axioms EMClassification.actualCover_lifted_spheres_separate
