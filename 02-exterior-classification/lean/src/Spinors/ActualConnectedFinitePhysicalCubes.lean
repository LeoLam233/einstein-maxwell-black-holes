import integration_tod3.SpinActualSpaceCubeVolume
import integration_tod3.SpinActualMarkedAtlasConnection
import Mathlib.Analysis.Convex.Topology

/-! The finite connected sets used in the physical Rellich argument
are produced from actual Cartesian chart cubes, not taken as
independent normalization regions. Given an annulus and any compact
set, the same finite open union contains both. -/
namespace EMClassification.Tod3.SpinCompactness
open Set Filter Function MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15000000

def actualFinitePhysicalPatchUnion {X ι : Type*} (V : ι→Set X) (s : Finset ι) : Set X :=
  ⋃ i∈s,V i

theorem actual_finite_physical_patch_union_single
    {X ι : Type*} (V : ι→Set X) (i : ι) :
    actualFinitePhysicalPatchUnion V {i}=V i := by
  classical
  ext x
  simp [actualFinitePhysicalPatchUnion]

theorem actual_finite_physical_patch_union_union
    {X ι : Type*} [DecidableEq ι] (V : ι→Set X) (s t : Finset ι) :
    actualFinitePhysicalPatchUnion V (s∪t)=
      actualFinitePhysicalPatchUnion V s∪actualFinitePhysicalPatchUnion V t := by
  ext x
  simp only [actualFinitePhysicalPatchUnion,mem_iUnion,Finset.mem_union,mem_union]
  constructor
  · rintro ⟨i,hi,hx⟩
    exact hi.elim (fun h=>Or.inl ⟨i,h,hx⟩) (fun h=>Or.inr ⟨i,h,hx⟩)
  · rintro (⟨i,hi,hx⟩|⟨i,hi,hx⟩)
    · exact ⟨i,Or.inl hi,hx⟩
    · exact ⟨i,Or.inr hi,hx⟩

theorem actual_connected_finite_physical_patch_union_cover
    {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (V : ι→Set X) (Vo : ∀ i,IsOpen (V i)) (Vc : ∀ i,IsPreconnected (V i))
    (cover : ∀ x,∃ i,x∈V i) (b : X) (K : Set X) (Kc : IsCompact K) :
    ∃ s : Finset ι,b∈actualFinitePhysicalPatchUnion V s ∧
      K⊆actualFinitePhysicalPatchUnion V s ∧
      IsOpen (actualFinitePhysicalPatchUnion V s) ∧
      IsPreconnected (actualFinitePhysicalPatchUnion V s) := by
  classical
  let G := actualFinitePhysicalPatchUnion V
  have Go (s : Finset ι) : IsOpen (G s) := isOpen_iUnion (fun i=>isOpen_iUnion (fun _=>Vo i))
  let W : Set X := {x | ∃ s : Finset ι,b∈G s ∧ x∈G s ∧ IsPreconnected (G s)}
  have bW : b∈W := by
    obtain ⟨i,h⟩ := cover b
    refine ⟨{i},?_,?_,?_⟩ <;>
      rw [show G {i}=V i from actual_finite_physical_patch_union_single V i]
    · exact h
    · exact h
    · exact Vc i
  have Wo : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨s,hb,hs,c⟩ := hx
    exact mem_of_superset ((Go s).mem_nhds hs) (fun y hy=>⟨s,hb,hy,c⟩)
  have Wco : IsOpen Wᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨i,hi⟩ := cover x
    apply mem_of_superset ((Vo i).mem_nhds hi)
    intro y hy hW
    obtain ⟨s,hb,hs,c⟩ := hW
    apply hx
    refine ⟨s∪{i},?_,?_,?_⟩ <;>
      rw [show G (s∪{i})=G s∪V i by
        unfold G
        rw [actual_finite_physical_patch_union_union,actual_finite_physical_patch_union_single]]
    · exact Or.inl hb
    · exact Or.inr hi
    · exact c.union y hs hy (Vc i)
  have all : W=univ := (show IsClopen W from ⟨isOpen_compl_iff.mp Wco,Wo⟩).eq_univ ⟨b,bW⟩
  choose s sb sh sc using fun x : X=>show x∈W from all.symm ▸ mem_univ x
  obtain ⟨S,CS⟩ := Kc.elim_finite_subcover (fun x : X=>G (s x)) (fun x=>Go (s x))
    (fun x _=>mem_iUnion.mpr ⟨x,sh x⟩)
  let parts := insert b S
  let A := parts.biUnion s
  have hA : G A=⋃ t∈parts,G (s t) := by
    ext x
    simp only [G,actualFinitePhysicalPatchUnion,mem_iUnion,A,Finset.mem_biUnion]
    constructor
    · rintro ⟨i,⟨t,tm,it⟩,xi⟩
      exact ⟨t,tm,i,it,xi⟩
    · rintro ⟨t,tm,i,it,xi⟩
      exact ⟨i,⟨t,tm,it⟩,xi⟩
  refine ⟨A,?_,?_,Go A,?_⟩
  · rw [show actualFinitePhysicalPatchUnion V A=G A from rfl,hA]
    exact mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨Finset.mem_insert_self _ _,sb b⟩⟩
  · intro x hx
    rw [show actualFinitePhysicalPatchUnion V A=G A from rfl,hA]
    obtain ⟨t,ht⟩ := mem_iUnion.mp (CS hx)
    obtain ⟨hT,hxT⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨Finset.mem_insert_of_mem hT,hxT⟩⟩
  · rw [show actualFinitePhysicalPatchUnion V A=G A from rfl,hA]
    have T : (⋃ t∈parts,G (s t))=⋃ t : {q : X // q∈parts},G (s t.val) := by
      ext x
      simp only [mem_iUnion,Subtype.exists]
    rw [T]
    exact isPreconnected_iUnion ⟨b,mem_iInter.mpr (fun t=>sb t.val)⟩ (fun t=>sc t.val)

theorem actual_spatial_atlas_precompact_cartesian_cube
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (A : ActualSpatialMetricAtlas M) (p : M) :
    let e := A.chart p
    let c := actualSpaceCubeCL (e p)
    ∃ δ>0,
      let U := e.symm '' (actualSpaceCubeCL ⁻¹' Metric.ball c δ)
      let K := e.symm '' (actualSpaceCubeCL ⁻¹' Metric.closedBall c δ)
      p∈U ∧ IsOpen U ∧ IsPreconnected U ∧ IsCompact K ∧ closure U⊆K ∧ K⊆e.source ∧
      actualSpaceCubeCL ⁻¹' Metric.closedBall c δ⊆e.target := by
  intro e c
  let Ω := actualSpaceCubeCL.symm ⁻¹' e.target
  have O : IsOpen Ω := e.open_target.preimage actualSpaceCubeCL.symm.continuous
  have qΩ : c∈Ω := by
    change actualSpaceCubeCL.symm (actualSpaceCubeCL (e p))∈e.target
    rw [actualSpaceCubeCL.symm_apply_apply]
    exact e.map_source (A.memSource p)
  obtain ⟨δ,d0,P⟩ := Metric.isOpen_iff.mp O c qΩ
  refine ⟨δ/2,half_pos d0,?_⟩
  intro U K
  let V := actualSpaceCubeCL ⁻¹' Metric.ball c (δ/2)
  let D := actualSpaceCubeCL ⁻¹' Metric.closedBall c (δ/2)
  have DE : D⊆e.target := by
    intro x hx
    have R : actualSpaceCubeCL x∈Metric.ball c δ :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (half_lt_self d0))
    have T := P R
    change actualSpaceCubeCL.symm (actualSpaceCubeCL x)∈e.target at T
    rwa [actualSpaceCubeCL.symm_apply_apply] at T
  have VD : V⊆D := preimage_mono Metric.ball_subset_closedBall
  have VE : V⊆e.target := VD.trans DE
  have pe : e p∈V := Metric.mem_ball_self (half_pos d0)
  have eq : U=e.source∩e ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨e.map_target (VE hy),by change e (e.symm y)∈V; rwa [e.right_inv (VE hy)]⟩
    · rintro ⟨hS,hV⟩
      exact ⟨e x,hV,e.left_inv hS⟩
  have Vo : IsOpen V := Metric.isOpen_ball.preimage actualSpaceCubeCL.continuous
  have Uo : IsOpen U := eq.symm ▸ e.continuousOn.isOpen_inter_preimage e.open_source Vo
  have KV : IsCompact D := by
    have T : D=actualSpaceCubeCL.symm '' Metric.closedBall c (δ/2) := by
      ext y
      constructor
      · exact fun h=>⟨actualSpaceCubeCL y,h,actualSpaceCubeCL.symm_apply_apply y⟩
      · rintro ⟨z,h,rfl⟩
        change actualSpaceCubeCL (actualSpaceCubeCL.symm z)∈Metric.closedBall c (δ/2)
        rwa [actualSpaceCubeCL.apply_symm_apply]
    rw [T]
    exact (isCompact_closedBall _ _).image actualSpaceCubeCL.symm.continuous
  have Kc : IsCompact K := KV.image_of_continuousOn (e.symm.continuousOn.mono DE)
  have Vc : IsPreconnected V := by
    have T : V=actualSpaceCubeCL.symm '' Metric.ball c (δ/2) := by
      ext y
      constructor
      · exact fun h=>⟨actualSpaceCubeCL y,h,actualSpaceCubeCL.symm_apply_apply y⟩
      · rintro ⟨z,h,rfl⟩
        change actualSpaceCubeCL (actualSpaceCubeCL.symm z)∈Metric.ball c (δ/2)
        rwa [actualSpaceCubeCL.apply_symm_apply]
    rw [T]
    exact ((convex_ball c (δ/2)).isPreconnected).image _ actualSpaceCubeCL.symm.continuous.continuousOn
  refine ⟨⟨e p,pe,e.left_inv (A.memSource p)⟩,Uo,Vc.image _ (e.symm.continuousOn.mono VE),
    Kc,closure_minimal (image_mono VD) Kc.isClosed,?_,DE⟩
  rintro _ ⟨y,hy,rfl⟩
  exact e.map_target (DE hy)


theorem actual_finite_connected_cartesian_cubes_contain_true_compact_and_annulus
    {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
    (A : ActualSpatialMetricAtlas M) (b : M) (J C : Set M)
    (Jc : IsCompact J) (Cc : IsCompact C) :
    ∃ (δ : M→ℝ) (N : Finset M),
      let V := fun p=>(A.chart p).symm ''
        (actualSpaceCubeCL ⁻¹' Metric.ball (actualSpaceCubeCL (A.chart p p)) (δ p))
      let K := fun p=>(A.chart p).symm ''
        (actualSpaceCubeCL ⁻¹' Metric.closedBall (actualSpaceCubeCL (A.chart p p)) (δ p))
      let U := actualFinitePhysicalPatchUnion V N
      b∈U ∧ J∪C⊆U ∧ IsOpen U ∧ IsPreconnected U ∧
      ∀ p∈N,0<δ p ∧ p∈V p ∧ IsCompact (K p) ∧ closure (V p)⊆K p ∧ K p⊆(A.chart p).source ∧
        actualSpaceCubeCL ⁻¹' Metric.closedBall (actualSpaceCubeCL (A.chart p p)) (δ p)⊆
          (A.chart p).target := by
  classical
  choose δ D P using fun p=>actual_spatial_atlas_precompact_cartesian_cube A p
  let V := fun p=>(A.chart p).symm ''
    (actualSpaceCubeCL ⁻¹' Metric.ball (actualSpaceCubeCL (A.chart p p)) (δ p))
  obtain ⟨N,hb,cover,uo,uc⟩ := actual_connected_finite_physical_patch_union_cover V
    (fun p=>(P p).2.1) (fun p=>(P p).2.2.1) (fun x=>⟨x,(P x).1⟩) b _ (Jc.union Cc)
  refine ⟨δ,N,hb,cover,uo,uc,fun p _=>?_⟩
  exact ⟨D p,(P p).1,(P p).2.2.2.1,(P p).2.2.2.2⟩

#print axioms actual_finite_connected_cartesian_cubes_contain_true_compact_and_annulus
#print axioms actual_connected_finite_physical_patch_union_cover
#print axioms actual_spatial_atlas_precompact_cartesian_cube
end
end EMClassification.Tod3.SpinCompactness
