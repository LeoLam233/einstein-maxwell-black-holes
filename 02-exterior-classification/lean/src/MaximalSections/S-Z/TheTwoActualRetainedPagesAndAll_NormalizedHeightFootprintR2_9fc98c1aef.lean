import C30RTod5TheSameActualCausalTubePaysBothGenuineRetainedPhysicalCopiesR5
import C30RTod5TheActualPhysicalFillingBandsRunBetweenTwoIdenticalRetainedRimsAndCoverTheWholeComplementR2

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
variable {K : Set (C30RBase H)} {d : K→ℝ} {I : Type*} {Y : I→Type*}
local notation "X" => (ActualFillingDouble d)
variable [ChartedSpace SpaceModel (ActualFillingDouble d)]

/-- The original zero-time compact seed for the height estimate is
the literal old product lift of the retained orbit core. After it
is read in the two actual physical pages, its images are exactly
the retained pages of that core, not bigger sets. Thus the same
actual angular path bands attach to that height footprint and
cover every remaining point. A marked, unrotated original outer
line connects the two copies of the very same reference orbit. -/
theorem c30rTod5_the_actual_original_zero_cut_is_the_whole_two_page_core_footprint_for_the_same_material_path_book
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    (t : M→ℝ) (time : ∀ a q,t (D.product (a,q)).val=a)
    (U : Set K) (uc : IsCompact U)
    (P : Bool→C30RBase H→X)
    (page : ∀ b (q : K),q∈U→P b q.val=actualFillingDoubleIncl d b q)
    (ref : C30RBase H)
    (G : ∀ i,ℝ×Y i→X) (Φ : ∀ i,StationaryFlow (Y i))
    (front : ∀ i y,(G i (0,y)).val.2∈U)
    (cover : ∀ x : X,x.val.2∈U ∨ ∃ (i : I) (z : ℝ×Y i),z.1∈Icc (0:ℝ) 1∧G i z=x)
    (i₀ : I) (y₀ : Y i₀) (nonrotating : ∀ θ,(Φ i₀).eval θ y₀=y₀)
    (refFront : G i₀ (0,y₀)=P true ref) (refBack : G i₀ (1,y₀)=P false ref) :
    let K₀ : Set H.outside := (fun q : K=>D.product (0,q.val)) '' U
    let path (i : I) (y : Y i) (z : ℝ×ℝ) := G i (z.2,(Φ i).eval z.1 y)
    let f (b : Bool) := c30rTod5OriginalRetainedProductPoint H (P b) (P b ref)
    let J := ((fun p : H.outside=>f true p.val) '' K₀)∪((fun p : H.outside=>f false p.val) '' K₀)
    IsCompact K₀ ∧ (∀ p∈K₀,t p.val=0) ∧ J={x : X | x.val.2∈U} ∧
      (∀ i (p : Y i) θ,path i p (θ,0)∈J) ∧
      (∀ x,x∈J ∨ ∃ (i : I) (p : Y i) (θ r : ℝ),r∈Icc (0:ℝ) 1 ∧ path i p (θ,r)=x) ∧
      path i₀ y₀ (0,0)=P true ref ∧ path i₀ y₀ (0,1)=P false ref ∧
      ∀ θ r,path i₀ y₀ (θ,r)=path i₀ y₀ (0,r) := by
  intro K₀ path f J
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  let k : K→H.actualOutsideOpen := fun q=>D.product (0,q.val)
  have kC : Continuous k := D.productSmooth.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  have kc : IsCompact K₀ := uc.image kC
  have center (b : Bool) (q : K) (Q : q∈U) : f b (k q).val=actualFillingDoubleIncl d b q := by
    change c30rTod5OriginalRetainedProductPoint H (P b) (P b ref)
      (D.product (0,q.val)).val=actualFillingDoubleIncl d b q
    rw [c30rTod5OriginalRetainedProductPoint_on_original_exterior,D.orbit]
    exact page b q Q
  have toImage (b : Bool) (q : K) (Q : q∈U) :
      actualFillingDoubleIncl d b q∈(fun p : H.outside=>f b p.val) '' K₀ :=
    ⟨k q,⟨q,Q,rfl⟩,center b q Q⟩
  have fromImage (b : Bool) (x : X) (Z : x∈(fun p : H.outside=>f b p.val) '' K₀) :
      x.val.2∈U := by
    obtain ⟨p,⟨q,Q,rfl⟩,e⟩ := Z
    change f b (k q).val=x at e
    have z := (center b q Q).symm.trans e
    have z' : q=x.val.2 := congrArg (fun v : X=>v.val.2) z
    exact z' ▸ Q
  have same : J={x : X | x.val.2∈U} := by
    ext x
    constructor
    · rintro (A|B)
      · exact fromImage true x A
      · exact fromImage false x B
    · intro A
      obtain ⟨⟨b,q⟩,eq⟩ := x.property
      have E : actualFillingDoubleIncl d b q=x := Subtype.ext eq
      have Q : q∈U := by
        have e : q=x.val.2 := congrArg Prod.snd eq
        exact e.symm ▸ A
      cases b with
      | false => exact Or.inr (E ▸ toImage false q Q)
      | true => exact Or.inl (E ▸ toImage true q Q)
  refine ⟨kc,?_,same,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨q,Q,rfl⟩
    exact time 0 q.val
  · intro i p θ
    rw [same]
    exact front i ((Φ i).eval θ p)
  · intro x
    rcases cover x with A|⟨i,z,Z,e⟩
    · exact Or.inl (same.symm ▸ A)
    · exact Or.inr ⟨i,z.2,0,z.1,Z,by simpa only [path,StationaryFlow.zero] using e⟩
  · simpa only [path,StationaryFlow.zero] using refFront
  · simpa only [path,StationaryFlow.zero] using refBack
  · intro θ r
    simp only [path,nonrotating]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_original_zero_cut_is_the_whole_two_page_core_footprint_for_the_same_material_path_book
