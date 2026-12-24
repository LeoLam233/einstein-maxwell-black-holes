import Mathlib.Analysis.Calculus.Deriv.Inv
import C30RSeatSpin.OriginalPhysicalEachNewAngularDiscCanCutAllOldNativeContourArcsTransverselyAndMissTheirExistingCrossingsR2

/-! A whole finite collection of the actual compact angular arcs admits a
single planar projection with finitely many tangent parameters. The data
are the two true tangent components in the very same chosen chart. The
denominator is never divided by a formal vertical zero: first apply the
previous null-critical-value argument to the compact positive slices of
its magnitude, then return to the full compact zero set of the projected
velocity. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

private theorem actual_planar_arc_closed_test_of_its_continuous_reading_is_compact
    {K : Set ℝ} (hK : IsCompact K) {f : ℝ→ℝ}
    (hf : ContinuousOn f K) {M : Set ℝ} (hm : IsClosed M) :
    IsCompact {x | x∈K ∧ f x∈M} := by
  let u : K→ℝ := fun x=>f x.val
  have uc : Continuous u := continuousOn_iff_continuous_domRestrict.mp hf
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have c := (hm.preimage uc).isCompact.image continuous_subtype_val
  have eq : (Subtype.val : K→ℝ) '' (u ⁻¹' M) = {x | x∈K ∧ f x∈M} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · intro hx
      exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  exact eq ▸ c

theorem the_actual_compact_regular_planar_arcs_admit_one_projection_with_only_finitely_many_nondegenerate_tangent_parameters
    {I : Type*} [Countable I] (K : I→Set ℝ) (d₁ d₂ : I→ℝ→ℝ)
    (Kc : ∀i,IsCompact (K i))
    (s₁ : ∀i x,x∈K i→DifferentiableAt ℝ (d₁ i) x)
    (s₂ : ∀i x,x∈K i→DifferentiableAt ℝ (d₂ i) x)
    (nonzero : ∀i x,x∈K i→d₁ i x≠0 ∨ d₂ i x≠0)
    (forbidden : Set ℝ) (counted : forbidden.Countable)
    (a b : ℝ) (ab : a<b) :
    ∃ proj∈Ioo a b,proj∉forbidden ∧
      ∀i,{x | x∈K i ∧ d₁ i x-proj*d₂ i x=0}.Finite ∧
        ∀x∈K i,d₁ i x-proj*d₂ i x=0→
          d₂ i x≠0 ∧ deriv (fun t=>d₁ i t-proj*d₂ i t) x≠0 := by
  let positive (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have ppos (n : ℕ) : 0<positive n := by
    dsimp [positive]
    positivity
  let slope (i : I) (x : ℝ) := d₁ i x/d₂ i x
  let cut (j : I×ℕ) := {x | x∈K j.1 ∧ positive j.2≤|d₂ j.1 x|}
  have c₁ (i : I) : ContinuousOn (d₁ i) (K i) :=
    fun x hx=>(s₁ i x hx).continuousAt.continuousWithinAt
  have c₂ (i : I) : ContinuousOn (d₂ i) (K i) :=
    fun x hx=>(s₂ i x hx).continuousAt.continuousWithinAt
  have cc (j : I×ℕ) : IsCompact (cut j) :=
    actual_planar_arc_closed_test_of_its_continuous_reading_is_compact
      (Kc j.1) (c₂ j.1).abs (M:=Ici (positive j.2)) isClosed_Ici
  have dcut (j : I×ℕ) (x : ℝ) (hx : x∈cut j) :
      DifferentiableAt ℝ (slope j.1) x :=
    (s₁ j.1 x hx.1).div (s₂ j.1 x hx.1)
      (abs_pos.mp ((ppos j.2).trans_le hx.2))
  obtain ⟨proj,inside,avoid,paid⟩ :=
    the_same_actual_angular_disc_admits_a_radius_transverse_to_every_registered_old_contour_arc_with_only_finitely_many_hits_and_no_old_double_points
      (id : ℝ→ℝ) (fun j : I×ℕ=>slope j.1) cut cc
      (fun j x hx=>(dcut j x hx).continuousAt.continuousWithinAt)
      dcut forbidden counted a b ab
  refine ⟨proj,inside,fun h=>avoid proj h rfl,?_⟩
  intro i
  let f (x : ℝ) := d₁ i x-proj*d₂ i x
  let S := {x | x∈K i ∧ f x=0}
  have sc : IsCompact S :=
    actual_planar_arc_closed_test_of_its_continuous_reading_is_compact
      (Kc i) ((c₁ i).sub (continuousOn_const.mul (c₂ i))) (M:={0}) isClosed_singleton
  have nz {x : ℝ} (hx : x∈S) : d₂ i x≠0 := by
    intro h
    rcases nonzero i x hx.1 with left|right
    · exact left (by simpa [f,h] using hx.2)
    · exact right h
  have sr {x : ℝ} (hx : x∈S) : slope i x=proj := by
    apply (div_eq_iff (nz hx)).2
    exact sub_eq_zero.mp hx.2
  have finite : S.Finite := by
    by_cases h : S.Nonempty
    · obtain ⟨x,hx,minimum⟩ := sc.exists_isMinOn h ((c₂ i).abs.mono (fun y hy=>hy.1))
      obtain ⟨n,small⟩ := exists_nat_one_div_lt (abs_pos.mpr (nz hx))
      have contains : S⊆{y | y∈cut (i,n) ∧ id (slope i y)=proj} := by
        intro y hy
        exact ⟨⟨hy.1,(show positive n < |d₂ i x| from small).le.trans (minimum hy)⟩,sr hy⟩
      exact (paid (i,n)).2.1.subset contains
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact Set.finite_empty
  refine ⟨finite,?_⟩
  intro x hx h0
  have own : x∈S := ⟨hx,h0⟩
  obtain ⟨n,small⟩ := exists_nat_one_div_lt (abs_pos.mpr (nz own))
  have inCut : x∈cut (i,n) := ⟨hx,(show positive n < |d₂ i x| from small).le⟩
  have derivative : deriv (slope i) x≠0 := (paid (i,n)).1 x inCut (sr own)
  have hRatio : HasDerivAt (fun t=>slope i t-proj) (deriv (slope i) x) x := (dcut (i,n) x inCut).hasDerivAt.sub_const proj
  have hProd := HasDerivAt.mul hRatio (s₂ i x hx).hasDerivAt
  have row : HasDerivAt (fun t=>(slope i t-proj)*d₂ i t) (deriv (slope i) x*d₂ i x) x := by
    have z : HasDerivAt (fun t=>(slope i t-proj)*d₂ i t) _ x := hProd
    simpa only [sr own,sub_self,zero_mul,mul_zero,zero_add,add_zero] using z
  have eq : f =ᶠ[𝓝 x] (fun t=>(slope i t-proj)*d₂ i t) := by
    filter_upwards [(s₂ i x hx).continuousAt.eventually_ne (nz own)] with t nt
    change d₁ i t-proj*d₂ i t = (d₁ i t/d₂ i t-proj)*d₂ i t
    rw [sub_mul,div_mul_cancel₀ _ nt]
  exact ⟨nz own,by rw [(row.congr_of_eventuallyEq eq).deriv]; exact mul_ne_zero derivative (nz own)⟩

#print axioms the_actual_compact_regular_planar_arcs_admit_one_projection_with_only_finitely_many_nondegenerate_tangent_parameters
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

