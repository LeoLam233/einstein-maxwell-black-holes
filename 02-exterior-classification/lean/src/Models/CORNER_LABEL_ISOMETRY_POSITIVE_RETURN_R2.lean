import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! C30R L2202–2221: compact isometric label flow returns to
each individual point at unbounded positive times. The distance
chart then turns approximate recurrence into exact fixation. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem original_compact_label_isometries_return_each_point
    {C:Type*} [MetricSpace C] [CompactSpace C]
    (P:ℝ→C→C) (Padd:∀u v y,P (u+v) y=P u (P v y))
    (iso:∀s,Isometry (P s)) (y:C) :
    ∃ t:ℕ→ℝ,Tendsto t atTop atTop ∧ Tendsto (fun n=>P (t n) y) atTop (𝓝 y) := by
  obtain ⟨p,σ,hσ,hlim⟩ := CompactSpace.tendsto_subseq (fun n:ℕ=>P (n:ℝ) y)
  let big := fun n:ℕ=>n+(n+1)
  let t := fun n:ℕ=>(σ (big n):ℝ)-(σ n:ℝ)
  have grow (n k:ℕ) : σ n+k≤σ (n+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h : σ (n+k)<σ (n+(k+1)) := hσ (by omega)
      omega
  have hbig : Tendsto big atTop atTop := tendsto_atTop.2 fun n=>
    (eventually_ge_atTop n).mono fun m h=>by
      change n≤m+(m+1)
      omega
  have ht : Tendsto t atTop atTop := by
    apply tendsto_atTop.2
    intro a
    obtain ⟨n,hn⟩ := exists_nat_gt a
    filter_upwards [eventually_ge_atTop n] with m hm
    have A : (σ m:ℝ)+(m+1:ℕ)≤(σ (big m):ℝ) := by
      exact_mod_cast grow m (m+1)
    have B : (n:ℝ)≤m := by exact_mod_cast hm
    change a≤(σ (big m):ℝ)-(σ m:ℝ)
    push_cast at A
    linarith only [A,B,hn]
  have C : Tendsto (fun n=>dist (P (σ (big n):ℝ) y) (P (σ n:ℝ) y)) atTop (𝓝 0) := by
    simpa only [dist_self,Function.comp_apply] using (hlim.comp hbig).dist hlim
  have e (n:ℕ) :
      dist (P (t n) y) y=dist (P (σ (big n):ℝ) y) (P (σ n:ℝ) y) := by
    rw [←(iso (σ n:ℝ)).dist_eq (P (t n) y) y,←Padd]
    have eq : (σ n:ℝ)+t n=(σ (big n):ℝ) := by unfold t;ring
    rw [eq]
  refine ⟨t,ht,?_⟩
  have h : Tendsto (fun n=>dist (P (t n) y) y) atTop (𝓝 0) := by simpa only [e] using C
  exact tendsto_iff_dist_tendsto_zero.mpr h

theorem original_label_return_distance_coordinate_fixes_exactly
    {C:Type*} [MetricSpace C] [CompactSpace C]
    (P:ℝ→C→C) (Padd:∀u v y,P (u+v) y=P u (P v y))
    (iso:∀s,Isometry (P s)) (y:C) (δ:ℝ)
    (chart:∀ᶠ z in 𝓝 y,∀ t:ℝ,z=P t y→∃ s:ℝ,|s|≤δ ∧ P s y=z) :
    ∃ T>0,P T y=y := by
  obtain ⟨t,ht,hy⟩ := original_compact_label_isometries_return_each_point P Padd iso y
  have hfar := ht.eventually (eventually_gt_atTop δ)
  have E : ∀ᶠ n in atTop, δ<t n ∧
      ∀ v:ℝ,P (t n) y=P v y→∃ s:ℝ,|s|≤δ ∧ P s y=P (t n) y :=
    hfar.and (hy.eventually chart)
  obtain ⟨n,hδ,hn⟩ := E.exists
  obtain ⟨s,hs,hfix⟩ := hn (t n) rfl
  have S : s≤δ := (le_abs_self s).trans hs
  refine ⟨t n-s,sub_pos.mpr (S.trans_lt hδ),?_⟩
  apply (iso s).injective
  rw [←Padd,show s+(t n-s)=t n by ring,hfix]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.original_compact_label_isometries_return_each_point
#print axioms EMClassification.WedgeEdge.original_label_return_distance_coordinate_fixes_exactly
