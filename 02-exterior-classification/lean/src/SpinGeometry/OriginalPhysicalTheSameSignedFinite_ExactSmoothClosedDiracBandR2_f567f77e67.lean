import C30RSeatSpin.OriginalPhysicalTheSameOpenSignedFiniteProductsPayTheOriginalGlobalCutoffWithoutAnotherNormalCoverR3
import C30RSeatSpin.OriginalPhysicalTheSameActualSignedInwardWriterUsesItsOwnPositiveClockOnTheEntireClosedDiracBandR2
import C30RSeatSpin.OriginalPhysicalTheOneActualFiniteInwardWriterUsesTheUnchangedPhysicalCutoffRatherThanAnotherSignedHeightR2

/-! One physical counted finite collar, one global cutoff, and one
inward writer. The reflected room is recognized by the unchanged
original physical projection rather than by a new choice of its corner
or angular label. The unbounded end depth stays separate. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Filter Topology Tod4 SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {X I P E : Type*} {Y : I→Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace SpaceModel X] [Fintype I] [∀i,TopologicalSpace (Y i)]
  [∀i,CompactSpace (Y i)] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E (Σi,Y i)]
local notation "Ω" => (Σi,Y i)

theorem the_same_actual_signed_finite_products_and_their_original_geometric_projection_pay_its_one_global_cutoff_and_exact_closed_inward_band
    (s₀ : X→ℝ) (sc : Continuous s₀) (ρ : X≃ₜ X) (inv : ∀x,ρ (ρ x)=x)
    (flip : ∀x,s₀ (ρ x)= -s₀ x)
    (proj : X→P) (projR : ∀x,proj (ρ x)=proj x)
    (own : I→Set P) (sep : Pairwise fun i j=>Disjoint (own i) (own j))
    (U : I→Set X) (uo : ∀i,IsOpen (U i))
    (disjoint : Pairwise fun i j=>Disjoint (U i) (U j))
    (J : ∀i,U i≃ₜY i×Ioo (-(1/2:ℝ)) (1/2))
    (read : ∀i x,(J i x).2.val=s₀ x.val)
    (mark : ∀i x,x∈U i → proj x∈own i)
    (covers : ∀x,s₀ x∈Ioo (-(1/2:ℝ)) (1/2) → ∃i,x∈U i)
    (sm : ∀i,ContMDiffOn CutModel RModel ∞ s₀ (U i))
    (ι : Ω×ℝ→X)
    (native : ContMDiffOn ((𝓘(ℝ,E)).prod RModel) CutModel ∞ ι
      ((univ : Set Ω)×ˢIoo (-(1/2:ℝ)) (1/2)))
    (literal : ∀i (y : Y i) r (hr : r∈Ioo (-(1/2:ℝ)) (1/2)),
      ι (⟨i,y⟩,r)=((J i).symm (y,⟨r,hr⟩)).val)
    (clock : ∀y r,r∈Ioo (-(1/2:ℝ)) (1/2) → s₀ (ι (y,r))=r)
    (cover : ∀x,s₀ x∈Ioo (-(1/2:ℝ)) (1/2) → ∃y,ι (y,s₀ x)=x)
    (fix : ∀y,ρ (ι (y,0))=ι (y,0)) :
    let P := {x : X|0<s₀ x}
    ∃ D : ActualPhysicalSphericalSeamNormalCover X I P,D.O=U ∧
      (∀i x,D.t i x=8*s₀ x) ∧
      let s := D.signed
      let ι' : Ω×ℝ→X := fun x=>ι (x.1,((1/2:ℝ)/4)*x.2)
      let W := (univ : Set Ω)×ˢIoo (-(4:ℝ)) 4
      ContMDiff CutModel RModel ∞ s ∧ P={x|0<s x} ∧
      (∀x,s (ρ x)= -s x) ∧ (∀x,s x=0↔x∉P ∧ ρ x∉P) ∧
      IsOpen W ∧ (univ : Set Ω)×ˢIcc (0:ℝ) 2⊆W ∧
      ContMDiffOn ((𝓘(ℝ,E)).prod RModel) CutModel ∞ ι' W ∧
      (∀x∈P,s x≤2 → ∃y,ι' (y,s x)=x) ∧ (∀y,ρ (ι' (y,0))=ι' (y,0)) ∧
      ∀y r,r∈Icc (0:ℝ) 2 → s (ι' (y,r))=r := by
  intro P
  obtain ⟨D,dU,dtime,dsm⟩ := the_actual_signed_product_rooms_supply_their_own_original_smooth_finite_cutoff_cover
    s₀ sc U uo disjoint J read covers sm
  have forwards (i : I) (x : X) (h : x∈U i) : ρ x∈U i := by
    have xs : s₀ x∈Ioo (-(1/2:ℝ)) (1/2) := (read i ⟨x,h⟩) ▸ (J i ⟨x,h⟩).2.property
    have reach : s₀ (ρ x)∈Ioo (-(1/2:ℝ)) (1/2) := by
      rw [flip]; exact ⟨by linarith only [xs.2],by linarith only [xs.1]⟩
    obtain ⟨j,hj⟩ := covers (ρ x) reach
    have same : i=j := by
      by_contra ne
      have v : proj x∈own j := (projR x) ▸ mark j (ρ x) hj
      exact Set.disjoint_left.mp (sep ne) (mark i x h) v
    exact same.symm ▸ hj
  have keep (i : I) (x : X) : x∈D.O i↔ρ x∈D.O i := by
    rw [dU]
    exact ⟨forwards i x,fun h=>inv x ▸ forwards i (ρ x) h⟩
  have anti (i : I) (x : X) (_h : x∈D.O i) : D.t i (ρ x)= -D.t i x := by
    rw [dtime,dtime,flip,mul_neg]
  have off (x : X) (h : ¬∃i,x∈D.O i) : ρ x∈P↔x∉P := by
    have noz : s₀ x≠0 := by
      intro eq
      apply h
      rw [dU]
      exact covers x (by rw [eq]; norm_num)
    change 0<s₀ (ρ x) ↔ ¬0<s₀ x
    rw [flip]
    exact ⟨fun a b=>by linarith only [a,b],fun h=>neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) noz)⟩
  obtain ⟨_,hside,hodd,hzero,_germ⟩ :=
    the_same_actual_finite_regular_normal_cover_gives_one_smooth_odd_cutoff_equal_to_its_true_local_normals_and_zero_exactly_on_the_seam
      D ρ inv (fun i x hx=>(keep i x).mp hx) anti off
  have pSide : P={x : X|0<s₀ x} := rfl
  obtain ⟨wo,wi,md,_sp,cov,fixed,clk⟩ :=
    the_same_smooth_inward_writer_pays_the_entire_closed_Dirac_band_in_its_own_signed_physical_clock
      s₀ ρ P pSide (1/2) (by norm_num) ι native fix clock cover
  let ι' : Ω×ℝ→X := fun x=>ι (x.1,((1/2:ℝ)/4)*x.2)
  let r₀ : X→ℝ := fun x=> s₀ x/((1/2:ℝ)/4)
  have dt (i : I) (x : X) (_hx : x∈D.O i) : D.t i x=r₀ x := by rw [dtime]; dsimp [r₀]; ring
  have land (p : Ω) (r : ℝ) (hr : r∈Icc (0:ℝ) 2) : ∃i,ι' (p,r)∈D.O i := by
    rcases p with ⟨i,y⟩
    have hp : ((1/2:ℝ)/4)*r∈Ioo (-(1/2:ℝ)) (1/2) :=
      ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
    refine ⟨i,?_⟩
    rw [dU]
    change ι (⟨i,y⟩,((1/2:ℝ)/4)*r)∈U i
    rw [literal i y _ hp]
    exact ((J i).symm (y,⟨_,hp⟩)).property
  obtain ⟨_normal,cov',clk'⟩ :=
    the_original_finite_cutoff_reads_its_exact_smooth_writer_and_has_no_other_points_in_its_positive_closed_band
      D r₀ ι' dt land clk cov
  exact ⟨D,dU,dtime,dsm,hside,hodd,hzero,wo,wi,md,cov',fixed,clk'⟩

#print axioms the_same_actual_signed_finite_products_and_their_original_geometric_projection_pay_its_one_global_cutoff_and_exact_closed_inward_band
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
