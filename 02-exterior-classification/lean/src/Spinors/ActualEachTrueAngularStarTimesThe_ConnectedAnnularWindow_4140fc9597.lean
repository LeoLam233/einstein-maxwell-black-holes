import integration_tod3.SpinActualTheActualSeparateSphericalCollarCreatesItsOwnOrientedReferenceWithoutATensorFrameAssumption
import integration_tod3.SpinActualFiniteStarMarkingProducesPhysicalGoodIntersectionsAndGenuineFaceSamples

namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {X B J:Type*} [TopologicalSpace X] [TopologicalSpace B]

def actualSpinWrittenAnnularStarIsThePhysicalAngularStarTimesEveryRadialHeight
    (V:TopologicalSpace.Opens X) (b:ℝ) (D:V≃ₜB×Ioi b)
    (e a:OpenPartialHomeomorph X SpaceModel) (src:e.source=(V:Set X)) (U:Set B)
    (read:∀x:V,x.val∈a.source ↔ (D x).1∈U) :
    (actualSpinAnnularChartOverlap e a)≃ₜU×Ioi b := by
  let O:=actualSpinAnnularChartOverlap e a
  let f:O→V:=fun y=>⟨e.symm y.val,by change e.symm y.val∈(V:Set X);rw [←src];exact e.map_target y.property.1⟩
  let g:(U×Ioi b)→V:=fun w=>D.symm (w.1.val,w.2)
  let k:O→U×Ioi b:=fun y=>(⟨(D (f y)).1,(read (f y)).mp y.property.2⟩,(D (f y)).2)
  let j:(U×Ioi b)→O:=fun w=>⟨e (g w).val,e.map_source (src.symm ▸ (g w).property),by
    change e.symm (e (g w).val)∈a.source
    rw [e.left_inv (src.symm ▸ (g w).property),read]
    simpa only [g,D.apply_symm_apply] using w.1.property⟩
  have fc:Continuous f:=by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun y=>(e.symm.continuousAt y.property.1).comp continuous_subtype_val.continuousAt
  have gc:Continuous g:=D.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have c:Continuous (D ∘ f):=D.continuous.comp fc
  refine {toFun:=k,invFun:=j,left_inv:=?_,right_inv:=?_,continuous_toFun:=?_,continuous_invFun:=?_}
  · intro y
    apply Subtype.ext
    change e ((D.symm ((D (f y)).1,(D (f y)).2)).val)=y.val
    rw [Prod.mk.eta,D.symm_apply_apply];exact e.right_inv y.property.1
  · intro w
    have eq:f (j w)=g w:=Subtype.ext (e.left_inv (src.symm ▸ (g w).property))
    apply Prod.ext
    · apply Subtype.ext
      change (D (f (j w))).1=w.1.val;rw [eq];exact congrArg Prod.fst (D.apply_symm_apply (w.1.val,w.2))
    · change (D (f (j w))).2=w.2;rw [eq];exact congrArg Prod.snd (D.apply_symm_apply (w.1.val,w.2))
  · exact ((continuous_fst.comp c).subtype_mk _).prodMk (continuous_snd.comp c)
  · apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun w=>(e.continuousAt (src.symm ▸ (g w).property)).comp (continuous_subtype_val.comp gc).continuousAt

theorem actual_spin_the_open_spherical_end_produces_its_reference_from_the_true_chart_and_original_marked_angular_stars_alone
    [Fintype J] [DecidableEq J] {A:ActualSpatialMetricAtlas X} (P:ActualC30RMarkedSpinPrelift A)
    (V:TopologicalSpace.Opens X) (b:ℝ) (D:V≃ₜB×Ioi b)
    (K:Set (Finset J)) (h:B≃ₜactualSpinBarycentricUnderlying K) (label:X→J)
    (marked:∀p x,x.val∈(A.chart p).source ↔ (D x).1∈actualSpinPhysicalOpenStar K h {label p})
    (e:OpenPartialHomeomorph X SpaceModel) (src:e.source=(V:Set X))
    (fwd:∀p,ContDiffOn ℝ ∞ (actualSpinAnnularForward e (A.chart p)) (actualSpinAnnularChartOverlap e (A.chart p)))
    (back:∀p,ContDiffOn ℝ ∞ (actualSpinAnnularForward (A.chart p) e) (actualSpinAnnularChartOverlap (A.chart p) e)) :
    ∃C:ActualSpinLocalReadOfIndependentCollarFrame P,C.window=(V:Set X) ∧
      ∀p x,x∈(V:Set X)→x∈(A.chart p).source→nativeSpinQMatrix (C.reference p x)=
        actualSpinOrientedAnnularNormalize (actualSpinAnnulusPhysicalFrameCovectors P e p (e x)) := by
  have sc (p:X) (ne:(actualSpinAnnularChartOverlap e (A.chart p):Set SpaceModel).Nonempty):
      SimplyConnectedSpace (actualSpinAnnularChartOverlap e (A.chart p)):=by
    let U:=actualSpinPhysicalOpenStar K h {label p}
    let H:=actualSpinWrittenAnnularStarIsThePhysicalAngularStarTimesEveryRadialHeight V b D e (A.chart p) src U (marked p)
    obtain ⟨y,hy⟩:=ne
    obtain ⟨_,ct,_,_⟩:=actual_spin_barycentric_registration_makes_the_actual_physical_star_open_and_contractible K h {label p} (Finset.singleton_nonempty _) ⟨(H ⟨y,hy⟩).1.val,(H ⟨y,hy⟩).1.property⟩
    let _ : ContractibleSpace U:=ct
    let _ : ContractibleSpace (Ioi b):=(convex_Ioi b).contractibleSpace (by exact ⟨b+1,by simp⟩)
    let _ : ContractibleSpace (actualSpinAnnularChartOverlap e (A.chart p)):=H.contractibleSpace
    infer_instance
  obtain ⟨C,scope,read⟩:=actual_spin_the_physical_annular_chart_itself_builds_one_common_reference_on_every_intersecting_star P e sc fwd back
  exact ⟨C,scope.trans src,fun p x hx hp=>read p x (src.symm ▸ hx) hp⟩

#print axioms actual_spin_the_open_spherical_end_produces_its_reference_from_the_true_chart_and_original_marked_angular_stars_alone
end
end EMClassification.Tod3.SpinObstruction