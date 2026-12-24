import integration_tod3.RecoveryActualGreenExactFaces

/-! Every collection of small positive true spherical radii around
the finitely many distinct physical centers, and every sufficiently
large outer radius, gives a genuine Green truncation. In particular
any one local radial flux may be compared while all other cuts and
the outer surface are held fixed. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Function Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_MP_finite_center_separation
    {I : Type*} [Fintype I] (p : I→SpaceModel) (inj : Function.Injective p) :
    ∃ δ > 0,∀ i j,i≠j→8*δ≤dist (p i) (p j) := by
  classical
  let D := (fun q : I×I=>dist (p q.1) (p q.2)) '' {q : I×I | q.1≠q.2}
  have df : D.Finite := Set.toFinite _
  have d0 : (0:ℝ)∉D := by
    rintro ⟨⟨i,j⟩,q,e⟩
    exact q (inj (dist_eq_zero.mp e))
  obtain ⟨r,r0,hr⟩ := Metric.mem_nhds_iff.mp (df.isClosed.isOpen_compl.mem_nhds d0)
  refine ⟨r/8,by positivity,?_⟩
  intro i j q
  have m : dist (p i) (p j)∈D := ⟨(i,j),q,rfl⟩
  have l : r≤dist (p i) (p j) := by
    by_contra! bad
    have b : dist (p i) (p j)∈ball (0:ℝ) r := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
      exact bad
    exact hr b m
  linarith

def actual_MP_pack_small_faces
    {I : Type*} (p : I→SpaceModel) (b : SpaceModel) (R δ : ℝ) (R0 : 0<R)
    (wide : ∀ i,dist (p i) b+2*δ < R)
    (apart : ∀ i j,i≠j→8*δ≤dist (p i) (p j))
    (r : I→ℝ) (r0 : ∀ i,0 < r i) (rδ : ∀ i,r i≤δ) :
    ActualMPSpherePacking I where
  center := p
  outerCenter := b
  outerLo := R
  outerHi := R+1
  innerLo := r
  innerHi := fun i=>2*r i
  outerLoPos := R0
  outerGap := by linarith
  innerLoPos := r0
  innerGap := fun i=>by linarith only [r0 i]
  inside := fun i=>by linarith only [rδ i,wide i]
  pair := fun i j h=>by linarith only [r0 i,r0 j,rδ i,rδ j,apart i j h]

def actual_MP_spherical_flux
    (J : Ix3→SpaceModel→ℝ) (b : SpaceModel) (r : ℝ) : ℝ :=
  ∫ ang : GraphUnitSphere,actualMPNormalSphereRead J b r ang ∂(volume : Measure SpaceModel).toSphere

theorem actual_MP_exact_faces_for_small_original_radii
    {I : Type*} [Fintype I] (p : I→SpaceModel) (b : SpaceModel) (R δ : ℝ) (R0 : 0<R)
    (wide : ∀ i,dist (p i) b+2*δ < R)
    (apart : ∀ i j,i≠j→8*δ≤dist (p i) (p j))
    (r : I→ℝ) (r0 : ∀ i,0 < r i) (rδ : ∀ i,r i≤δ)
    (G V : SpaceModel→ℝ)
    (G2 : ContDiffOn ℝ 2 G ((range p)ᶜ)) (V2 : ContDiffOn ℝ 2 V ((range p)ᶜ))
    (ΔG : ∀ x∉range p,actualMPWrittenLaplacian G x=0)
    (ΔV : ∀ x∉range p,actualMPWrittenLaplacian V x=0) :
    actual_MP_spherical_flux (actualMPWrittenGreenCurrent G V) b R=
      ∑ i : I,actual_MP_spherical_flux (actualMPWrittenGreenCurrent G V) (p i) (r i) :=
  (actual_MP_pack_small_faces p b R δ R0 wide apart r r0 rδ).true_Green_faces_balance_exact G V G2 V2 ΔG ΔV

theorem actual_MP_individual_true_center_flux_constant_small
    {I : Type*} [Fintype I] (p : I→SpaceModel) (inj : Function.Injective p)
    (G V : SpaceModel→ℝ)
    (G2 : ContDiffOn ℝ 2 G ((range p)ᶜ)) (V2 : ContDiffOn ℝ 2 V ((range p)ᶜ))
    (ΔG : ∀ x∉range p,actualMPWrittenLaplacian G x=0)
    (ΔV : ∀ x∉range p,actualMPWrittenLaplacian V x=0) :
    ∃ δ > 0,∀ (i : I) (r s : ℝ), 0 < r → 0 < s → r ≤ δ → s ≤ δ →
      actual_MP_spherical_flux (actualMPWrittenGreenCurrent G V) (p i) r=
        actual_MP_spherical_flux (actualMPWrittenGreenCurrent G V) (p i) s := by
  classical
  obtain ⟨δ,d0,apart⟩ := actual_MP_finite_center_separation p inj
  obtain ⟨A,hA⟩ := (finite_range p).isCompact.isBounded.exists_norm_le
  let R := max A 0+2*δ+1
  have R0 : 0<R := by unfold R; linarith only [d0,le_max_right A 0]
  have wide (i : I) : dist (p i) (0:SpaceModel)+2*δ < R := by
    rw [dist_zero_right]
    have n := (hA (p i) ⟨i,rfl⟩).trans (le_max_left A 0)
    unfold R
    linarith only [n]
  refine ⟨δ,d0,?_⟩
  intro i r s rp sp rδ sδ
  let Rr := Function.update (fun _ : I=>δ) i r
  let Rs := Function.update (fun _ : I=>δ) i s
  have Rr0 (j : I) : 0 < Rr j := by by_cases h : j=i <;> simp [Rr,h,rp,d0]
  have Rs0 (j : I) : 0 < Rs j := by by_cases h : j=i <;> simp [Rs,h,sp,d0]
  have Rr1 (j : I) : Rr j≤δ := by by_cases h : j=i <;> simp [Rr,h,rδ]
  have Rs1 (j : I) : Rs j≤δ := by by_cases h : j=i <;> simp [Rs,h,sδ]
  let J := actualMPWrittenGreenCurrent G V
  have E := (actual_MP_exact_faces_for_small_original_radii p 0 R δ R0 wide apart Rr Rr0 Rr1
    G V G2 V2 ΔG ΔV).symm.trans (actual_MP_exact_faces_for_small_original_radii p 0 R δ R0
      wide apart Rs Rs0 Rs1 G V G2 V2 ΔG ΔV)
  change (∑ j : I,actual_MP_spherical_flux J (p j) (Rr j))=
    ∑ j : I,actual_MP_spherical_flux J (p j) (Rs j) at E
  have Z : (∑ j ∈ Finset.univ.erase i,actual_MP_spherical_flux J (p j) (Rr j))=
      ∑ j ∈ Finset.univ.erase i,actual_MP_spherical_flux J (p j) (Rs j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h : j≠i := Finset.ne_of_mem_erase hj
    simp only [Rr,Rs,Function.update_of_ne h]
  have e₁ := Finset.sum_erase_add _ (fun j=>actual_MP_spherical_flux J (p j) (Rr j)) (Finset.mem_univ i)
  have e₂ := Finset.sum_erase_add _ (fun j=>actual_MP_spherical_flux J (p j) (Rs j)) (Finset.mem_univ i)
  rw [←e₁,←e₂,Z] at E
  have h := add_left_cancel E
  simpa only [Rr,Rs,Function.update_self] using h

#print axioms actual_MP_finite_center_separation
#print axioms actual_MP_exact_faces_for_small_original_radii
#print axioms actual_MP_individual_true_center_flux_constant_small
end
end EMClassification.Tod3.Recovery
