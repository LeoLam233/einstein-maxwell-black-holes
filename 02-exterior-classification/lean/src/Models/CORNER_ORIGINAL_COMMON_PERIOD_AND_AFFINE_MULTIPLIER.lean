import TOD2_CORNER_LABEL_ORTHOGONAL_RETURN_SQUARE_R2
import TOD2_CORNER_LABEL_ISOMETRY_POSITIVE_RETURN_R2
import Mathlib.Topology.Connected.Clopen

/-! C30R L2214–2254: the doubled return has identity first jet
and hence one global period. The normal affine multiplier is
strictly greater than one once a positive axial reference
point is advanced by any of the original iterates. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem original_connected_labels_global_from_fixed_first_jet
    {C:Type*} [TopologicalSpace C] [ConnectedSpace C] (F:C→C)
    (J:Set C) (closed:IsClosed J)
    (loc:∀ y∈J,∀ᶠ z in 𝓝 y,z∈J)
    (one:∃ y∈J,True) (actual:∀ y∈J,F y=y) :
    ∀ y,F y=y := by
  have O : IsOpen J := isOpen_iff_mem_nhds.mpr fun y hy=>loc y hy
  have U : J=univ := IsClopen.eq_univ ⟨closed,O⟩ (by
    obtain ⟨y,hy,_⟩ := one
    exact ⟨y,hy⟩)
  intro y
  apply actual y
  rw [U]
  exact mem_univ y

theorem original_common_positive_label_period_from_stationary_return
    {C:Type*} [MetricSpace C] [CompactSpace C]
    (P:ℝ→C→C) (Padd:∀u v y,P (u+v) y=P u (P v y))
    (iso:∀s,Isometry (P s)) (y:C) (δ:ℝ)
    (chart:∀ᶠ z in 𝓝 y,∀ t:ℝ,z=P t y→∃ s:ℝ,|s|≤δ ∧ P s y=z)
    (J:ℝ→Matrix (Fin 2) (Fin 2) ℝ)
    (square:∀ t,P t y=y→J t*J t=1)
    (chain:∀ t,P t y=y→J (t+t)=J t*J t)
    (rigidity:∀ t,P t y=y→J t=1→∀ z,P t z=z) :
    ∃ T>0,∀ z,P T z=z := by
  obtain ⟨t,t0,T⟩ := original_label_return_distance_coordinate_fixes_exactly P Padd iso y δ chart
  have D : P (t+t) y=y := by rw [Padd,T,T]
  have K : J (t+t)=1 := (chain t T).trans (square t T)
  exact ⟨t+t,add_pos t0 t0,rigidity (t+t) D K⟩

theorem original_horizon_axial_multiplier_positive_advance
    (a A:ℝ) (a0:0<a) (A0:0<A) (n:ℕ) (advance:A<a^n*A) :
    1<a := by
  by_contra! H
  have N : a^n≤1 := pow_le_one₀ a0.le H
  exact (not_lt_of_ge (by simpa using mul_le_mul_of_nonneg_right N A0.le)) advance

theorem original_horizon_affine_axis_renormalizes_at_actual_fixed_origin
    (a b q:ℝ) (ha:1<a) (advance:q<a*q+b) :
    let o := b/(1-a)
    a*o+b=o ∧ 0<q-o ∧
      (∀ x,a*x+b-o=a*(x-o)) ∧
      (q-o=(a*q+b-q)/(a-1)) := by
  dsimp only
  have h : 1-a≠0 := sub_ne_zero.mpr ha.ne
  have k : a-1≠0 := sub_ne_zero.mpr ha.ne'
  have eq : a*(b/(1-a))+b=b/(1-a) := by field_simp [h];ring
  have A : q-b/(1-a)=(a*q+b-q)/(a-1) := by field_simp [h,k];ring
  exact ⟨eq,by rw [A]; exact div_pos (sub_pos.mpr advance) (sub_pos.mpr ha),
    fun x=>by linarith only [eq],A⟩

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.original_connected_labels_global_from_fixed_first_jet
#print axioms EMClassification.WedgeEdge.original_common_positive_label_period_from_stationary_return
#print axioms EMClassification.WedgeEdge.original_horizon_axial_multiplier_positive_advance
#print axioms EMClassification.WedgeEdge.original_horizon_affine_axis_renormalizes_at_actual_fixed_origin
