import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Lattice.Fold

namespace EMClassification.Tod4
open Set Function
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Pick a finite subcover on the very same compact angular body before
choosing any late truncation. The monotone price can ask for a smaller
common radius and screen lower bound, and larger coefficient bounds.
Its witness is still the point's own original chart, never a chart on
a replacement angular surface. -/
theorem c30rTod5_a_compact_physical_angle_body_admits_one_uniform_monotone_native_price
    {C : Type*} [TopologicalSpace C] [CompactSpace C]
    (P : ℕ→C→Prop)
    (mono : ∀ {n m},n≤m→∀ y,P n y→P m y)
    (own : ∀ y:C,∃ n:ℕ,∃ U:Set C,IsOpen U ∧ y∈U ∧ ∀ z∈U,P n z) :
    ∃ n:ℕ,∀ y:C,P n y := by
  classical
  choose n U Uo hit price using own
  obtain ⟨I,Ic⟩ := isCompact_univ.elim_finite_subcover U Uo
    (fun y _=>mem_iUnion.mpr ⟨y,hit y⟩)
  refine ⟨I.sup n,?_⟩
  intro z
  obtain ⟨y,Y⟩ := mem_iUnion.mp (Ic (mem_univ z))
  obtain ⟨YI,UY⟩ := mem_iUnion.mp Y
  exact mono (Finset.le_sup (f:=n) YI) z (price y z UY)

/-- A convenient real-valued version of the same compact choice. On a
genuine small end use one common smaller width and screen bound and one
larger control on the actual written coefficients. -/
theorem c30rTod5_a_single_late_physical_radius_and_spatial_lower_bound_fit_every_true_angular_chart
    {C : Type*} [TopologicalSpace C] [CompactSpace C]
    (P : ℝ→ℝ→ℝ→C→Prop)
    (mono : ∀ {r d K r' d' K'},r'≤r→d'≤d→K≤K'→∀ y,P r d K y→P r' d' K' y)
    (own : ∀ y:C,∃ r d K:ℝ,0<r ∧ 0<d ∧ 0≤K ∧
      ∃ U:Set C,IsOpen U ∧ y∈U ∧ ∀ z∈U,P r d K z) :
    ∃ r d K:ℝ,0<r ∧ 0<d ∧ 0≤K ∧ ∀ y:C,P r d K y := by
  let S (n:ℕ) : ℝ := (n:ℝ)+1
  have sp (n:ℕ) : 0<S n := by dsimp only [S];positivity
  have sm {n m:ℕ}(h:n≤m) : S n≤S m := by
    dsimp only [S]
    exact add_le_add (show (n:ℝ)≤(m:ℝ) from Nat.cast_le.mpr h) le_rfl
  obtain ⟨n,all⟩:=c30rTod5_a_compact_physical_angle_body_admits_one_uniform_monotone_native_price
    (fun n y=>P (S n)⁻¹ (S n)⁻¹ (S n) y)
    (fun h y a=>mono ((inv_le_inv₀ (sp _) (sp _)).mpr (sm h))
      ((inv_le_inv₀ (sp _) (sp _)).mpr (sm h)) (sm h) y a) (by
      intro y
      obtain ⟨r,d,K,rp,dp,_,U,o,Y,l⟩:=own y
      obtain ⟨n,hn⟩:=exists_nat_gt (max K (max r⁻¹ d⁻¹))
      have s : max K (max r⁻¹ d⁻¹)≤S n := hn.le.trans (show (n:ℝ)≤(n:ℝ)+1 from le_add_of_nonneg_right zero_le_one)
      have rS : r⁻¹≤S n := ((le_max_left _ _).trans (le_max_right _ _)).trans s
      have dS : d⁻¹≤S n := ((le_max_right _ _).trans (le_max_right _ _)).trans s
      refine ⟨n,U,o,Y,fun z Z=>mono ?_ ?_ ((le_max_left _ _).trans s) z (l z Z)⟩
      · simpa only [inv_inv] using ((inv_le_inv₀ (sp n) (inv_pos.mpr rp)).mpr rS)
      · simpa only [inv_inv] using ((inv_le_inv₀ (sp n) (inv_pos.mpr dp)).mpr dS))
  exact ⟨(S n)⁻¹,(S n)⁻¹,S n,inv_pos.mpr (sp n),inv_pos.mpr (sp n),(sp n).le,all⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_compact_physical_angle_body_admits_one_uniform_monotone_native_price
#print axioms EMClassification.Tod4.c30rTod5_a_single_late_physical_radius_and_spatial_lower_bound_fit_every_true_angular_chart
