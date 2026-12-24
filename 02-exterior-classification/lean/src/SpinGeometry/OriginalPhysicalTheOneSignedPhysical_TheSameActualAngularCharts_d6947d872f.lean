import C30RSeatSpin.OriginalPhysicalTheSameActualSignedCoordinatesProvideBothTheSmoothInwardWriterAndItsOwnSmoothNormalR3
import C30RSeatSpin.OriginalPhysicalTheSameSignedFiniteDoubleUsesItsOwnCutoffAndOneExactSmoothClosedDiracBandR2

/-! All finite collar inputs of the measured Dirac argument come from
the one native signed physical atlas. The collar is neither chosen
again nor identified with a standard smooth spherical coordinate. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {X I P E : Type*} {Y : I→Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace SpaceModel X] [Fintype I] [∀i,TopologicalSpace (Y i)] [∀i,Nonempty (Y i)]
  [∀i,CompactSpace (Y i)] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [∀i,ChartedSpace E (Y i)]
local notation "Ω" => (Σi,Y i)
local notation "AM" => 𝓘(ℝ,E)
local notation "SM" => 𝓘(ℝ,SpaceModel)

theorem the_one_actual_signed_physical_room_atlas_builds_its_own_smooth_global_cutoff_and_entire_finite_Dirac_band_in_the_same_native_angular_charts
    (s₀ : X→ℝ) (sc : Continuous s₀) (ρ : X≃ₜ X) (inv : ∀x,ρ (ρ x)=x)
    (flip : ∀x,s₀ (ρ x)= -s₀ x) (fix : ∀x,s₀ x=0→ρ x=x)
    (proj : X→P) (projR : ∀x,proj (ρ x)=proj x)
    (own : I→Set P) (sep : Pairwise fun i j=>Disjoint (own i) (own j))
    (U : I→Set X) (uo : ∀i,IsOpen (U i))
    (disjoint : Pairwise fun i j=>Disjoint (U i) (U j))
    (J : ∀i,U i≃ₜY i×Ioo (-(1/2:ℝ)) (1/2))
    (read : ∀i x,(J i x).2.val=s₀ x.val)
    (mark : ∀i x,x∈U i → proj x∈own i)
    (covers : ∀x,s₀ x∈Ioo (-(1/2:ℝ)) (1/2) → ∃i,x∈U i)
    (af : ∀i (p : Y i),ContMDiffOn AM AM ∞ (chartAt E p) (chartAt E p).source)
    (ab : ∀i (p : Y i),ContMDiffOn AM AM ∞ (chartAt E p).symm (chartAt E p).target)
    (actual : ∀i (p : Y i) r,r∈Ioo (-(1/2:ℝ)) (1/2) →
      ∃ (V : Set (Y i×ℝ)) (k : OpenPartialHomeomorph X SpaceModel) (θ : OpenPartialHomeomorph (Y i) E)
        (L : (ℝ×E)≃L[ℝ] SpaceModel),
        IsOpen V ∧ (p,r)∈V ∧ ContMDiffOn SM SM ∞ k k.source ∧ ContMDiffOn SM SM ∞ k.symm k.target ∧
        ContMDiffOn AM AM ∞ θ θ.source ∧
        ∀ z∈V,∃ hz : z.2∈Ioo (-(1/2:ℝ)) (1/2),z.1∈θ.source ∧
          L (z.2,θ z.1)∈k.target ∧
          ((J i).symm (z.1,⟨z.2,hz⟩)).val=k.symm (L (z.2,θ z.1))) :
    let Q := {x : X|0<s₀ x}
    letI : ChartedSpace E Ω := nativeActualDisjointFiniteAngularChartedSpace (C:=Y) (E:=E)
    ∃ (D : ActualPhysicalSphericalSeamNormalCover X I Q) (ι : Ω×ℝ→X),
      let s := D.signed
      let W := (univ : Set Ω)×ˢIoo (-(4:ℝ)) 4
      D.O=U ∧ (∀i x,D.t i x=8*s₀ x) ∧
      ContMDiff CutModel RModel ∞ s ∧ Q={x|0<s x} ∧
      (∀x,s (ρ x)= -s x) ∧ (∀x,s x=0↔x∉Q ∧ ρ x∉Q) ∧
      IsOpen W ∧ (univ : Set Ω)×ˢIcc (0:ℝ) 2⊆W ∧
      ContMDiffOn ((𝓘(ℝ,E)).prod RModel) CutModel ∞ ι W ∧
      (∀x∈Q,s x≤2 → ∃y,ι (y,s x)=x) ∧ (∀y,ρ (ι (y,0))=ι (y,0)) ∧
      (∀y r,r∈Icc (0:ℝ) 2 → s (ι (y,r))=r) ∧
      IsCompact (univ : Set Ω) ∧
      (∀p : Ω,ContMDiffOn AM AM ∞ (chartAt E p).symm (chartAt E p).target) ∧
      ∀ i (y : Y i) r,r∈Icc (0:ℝ) 2 →
        ∃ hr : ((1/2:ℝ)/4)*r∈Ioo (-(1/2:ℝ)) (1/2),
          ι (⟨i,y⟩,r)=((J i).symm (y,⟨((1/2:ℝ)/4)*r,hr⟩)).val := by
  classical
  let Q := {x : X|0<s₀ x}
  letI : ChartedSpace E Ω := nativeActualDisjointFiniteAngularChartedSpace (C:=Y) (E:=E)
  obtain ⟨sm,n,ns,nread,nclock,ncover,nfix⟩ :=
    the_same_actual_signed_spatial_coordinate_changes_write_both_the_smooth_inward_band_and_its_own_smooth_normal
      s₀ ρ fix (1/2) (by norm_num) U uo J covers read ab actual
  obtain ⟨D,eq,tt,cut,side,anti,zero,wo,wi,native,cov,fixNew,clock⟩ :=
    the_same_actual_signed_finite_products_and_their_original_geometric_projection_pay_its_one_global_cutoff_and_exact_closed_inward_band
      s₀ sc ρ inv flip proj projR own sep U uo disjoint J read mark covers sm n ns nread nclock ncover nfix
  let ι : Ω×ℝ→X := fun x=>n (x.1,((1/2:ℝ)/4)*x.2)
  refine ⟨D,ι,eq,tt,cut,side,anti,zero,wo,wi,native,cov,fixNew,clock,
    the_finite_body_of_its_actual_compact_angular_components_is_compact,?_,?_⟩
  · rintro ⟨i,p⟩
    exact the_unchanged_angular_inverse_writes_smoothly_in_the_actual_sigma_atlas i p (af i) (ab i p)
  · intro i y r hr
    have h : ((1/2:ℝ)/4)*r∈Ioo (-(1/2:ℝ)) (1/2) :=
      ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
    exact ⟨h,nread i y _ h⟩

#print axioms the_one_actual_signed_physical_room_atlas_builds_its_own_smooth_global_cutoff_and_entire_finite_Dirac_band_in_the_same_native_angular_charts
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
