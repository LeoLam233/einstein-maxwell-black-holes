import DOC_ACTUAL_CUT_WRITTEN_LOCAL_INVERSE

open Set
open scoped Manifold ContDiff Topology
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualCutProjection_localOpenBranch
    (H : ClassificationInput (M:=M) (S:=S)) (x : S)
    (out : H.cut.inclusion x ∈ H.outside)
    (timelike : FutureTimelike H.g H.timeDirection (H.cut.inclusion x) (H.T (H.cut.inclusion x))) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ∃ ψ : M → OrbitSpace H.flow H.outside,
      (∀ p : H.outside, ψ p.val = H.actualOrbitProjection p) ∧
      ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ U ⊆ H.cut.inclusion ⁻¹' H.outside ∧
        IsOpen ((ψ ∘ H.cut.inclusion) '' U) ∧ InjOn (ψ ∘ H.cut.inclusion) U := by
  let N := H.actualOutsideOpen
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Q := H.actualOrbitIsManifold
  obtain ⟨ψ,read,K,hs,_,written,_⟩ := H.actualCutWrittenLocalInverse x out timelike
  let j := H.cut.inclusion
  let f := ψ ∘ j
  let e := extChartAt CutModel x
  let d := extChartAt CutModel (f x)
  let J := j ⁻¹' H.outside
  let U₁ := e.source ∩ e ⁻¹' K.source
  let U₂ := J ∩ f ⁻¹' d.source
  let U := U₁ ∩ U₂
  have hJ : IsOpen J := H.actualOutside_isOpen.preimage H.cut.smooth.continuous
  have hψ : ContMDiffOn STModel CutModel ∞ ψ H.outside := by
    have ha : ContMDiff STModel CutModel ∞ (fun p : N => ψ p.val) :=
      H.actualOrbitProjection_smooth.congr (fun p => read p)
    intro y hy
    exact ((contMDiffAt_subtype_iff (I:=STModel) (I':=CutModel) (U:=N) (f:=ψ)).mp
      (ha ⟨y,hy⟩)).contMDiffWithinAt
  have hf : ContinuousOn f J :=
    hψ.continuousOn.comp H.cut.smooth.continuous.continuousOn (fun _ hp => hp)
  have hU₁ : IsOpen U₁ := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) K.open_source
  have hU₂ : IsOpen U₂ := hf.isOpen_inter_preimage hJ (isOpen_extChartAt_source (f x))
  have hU : IsOpen U := hU₁.inter hU₂
  have hx : x ∈ U := ⟨⟨mem_extChartAt_source x,hs⟩,out,mem_extChartAt_source (f x)⟩
  let A : Set SpaceModel := e '' U
  have hA : IsOpen A := by
    have aEq : A = e.target ∩ e.symm ⁻¹' U := by
      ext z
      constructor
      · rintro ⟨y,hy,rfl⟩
        refine ⟨e.map_source hy.1.1,?_⟩
        change e.symm (e y) ∈ U
        rw [e.left_inv hy.1.1]
        exact hy
      · intro hz
        exact ⟨e.symm z,hz.2,e.right_inv hz.1⟩
    rw [aEq]
    exact (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hU
  have hAK : A ⊆ K.source := by rintro _ ⟨y,hy,rfl⟩; exact hy.1.2
  have hKA : IsOpen (K '' A) := K.isOpen_image_of_subset_source hA hAK
  have wr (y : S) (hy : y ∈ U) : K (e y) = d (f y) := by
    exact (written (e y)).trans (congrArg (fun p => d (f p)) (e.left_inv hy.1.1))
  have openImage : IsOpen (f '' U) := by
    have img : f '' U = d.source ∩ d ⁻¹' (K '' A) := by
      ext q
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨hy.2.2,⟨e y,⟨y,hy,rfl⟩,wr y hy⟩⟩
      · intro hq
        obtain ⟨_,⟨y,hy,rfl⟩,hyq⟩ := hq.2
        exact ⟨y,hy,d.injOn hy.2.2 hq.1 ((wr y hy).symm.trans hyq)⟩
    rw [img]
    exact (continuousOn_extChartAt (f x)).isOpen_inter_preimage (isOpen_extChartAt_source (f x)) hKA
  refine ⟨ψ,read,U,hU,hx,fun _ h => h.2.1,openImage,?_⟩
  intro y hy z hz eq
  apply e.injOn hy.1.1 hz.1.1
  apply K.injOn hy.1.2 hz.1.2
  exact (wr y hy).trans ((congrArg d eq).trans (wr z hz).symm)

end EMClassification

#print axioms EMClassification.ClassificationInput.actualCutProjection_localOpenBranch
