import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Independent local arguments for Corollary 18.3. The geometric inputs,
including the generator charts and the section of Proposition 8.1, are
checked separately. This file uses no C30R import. -/
namespace C30RAuditCoverage
open Set Filter Topology Function
noncomputable section
set_option autoImplicit false

/-- In the lower graph no differentiability is required at zeros of the gap. -/
def positiveLaw (d : ℝ → ℝ) (a b C : ℝ) : Prop :=
  ContinuousOn d (Icc a b) ∧
    ∀ x ∈ Ioo a b, 0 < d x → ∃ v : ℝ, HasDerivAt d v x ∧ 0 < v + C * d x

theorem persists {d : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : positiveLaw d a b C) (ha : 0 < d a) : 0 < d b := by
  by_contra! hn
  let B := Icc a b ∩ d ⁻¹' Iic 0
  have compact : IsCompact B := isCompact_Icc.of_isClosed_subset
    (hd.1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨u,hu,hfirst⟩ := compact.exists_isMinOn ⟨b,⟨hab,le_rfl⟩,hn⟩ continuous_id.continuousOn
  have hu0 : d u ≤ 0 := hu.2
  have hau : a < u :=
    lt_of_le_of_ne hu.1.1 fun eq => not_lt.mpr hu0 (eq ▸ ha)
  have sub : Icc a u ⊆ Icc a b := Icc_subset_Icc_right hu.1.2
  let f := fun x : ℝ => Real.exp (C*x)*d x
  have hcont : ContinuousOn f (Icc a u) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hd.1.mono sub)
  have mono : StrictMonoOn f (Icc a u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    rw [interior_Icc]
    intro x hx
    have hx' : x ∈ Ioo a b := ⟨hx.1,hx.2.trans_le hu.1.2⟩
    have dx : 0 < d x := by
      by_contra! h
      exact not_le.mpr hx.2 (hfirst (show x ∈ B from ⟨Ioo_subset_Icc_self hx',h⟩))
    obtain ⟨v,hv,hv'⟩ := hd.2 x hx' dx
    have diff := ((hasDerivAt_id' x).const_mul C).exp.fun_mul hv
    unfold f
    rw [diff.deriv]
    convert mul_pos (Real.exp_pos (C*x)) hv' using 1
    ring
  have lt : Real.exp (C*a)*d a < Real.exp (C*u)*d u :=
    mono (left_mem_Icc.mpr hau.le) (right_mem_Icc.mpr hau.le) hau
  exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hu0)
    ((mul_pos (Real.exp_pos _) ha).trans lt)

/-- Projection of the closure of the strictly lower graph at zero gap.
Points of the artificially continued graph are not all edge points. -/
def edge {Y : Type*} [TopologicalSpace Y] (g : ℝ → Y → ℝ) (t : ℝ) (y : Y) : Prop :=
  g t y = 0 ∧ (t,y) ∈ closure {z : ℝ × Y | 0 < g z.1 z.2}

/-- Move approximating points with different starting times to the SAME later
time. A zero limit gives a second edge point, not a uniform derivative bound. -/
theorem transverse_disk {Y : Type*} [TopologicalSpace Y] {g : ℝ → Y → ℝ}
    {a b C : ℝ} {p : Y} {s : ℕ → ℝ} {y : ℕ → Y}
    (hab : a < b) (hs : Tendsto s atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 p))
    (start : ∀ᶠ n in atTop, 0 < g (s n) (y n))
    (law : ∀ᶠ n in atTop, positiveLaw (fun t => g t (y n)) (s n) b C)
    (hc : ContinuousAt (g b) p) (ha : g a p = 0)
    (unique : ∀ u v, edge g u p → edge g v p → u = v) :
    ∀ᶠ z in 𝓝 p, 0 < g b z := by
  have orig : edge g a p := ⟨ha,mem_closure_of_tendsto (hs.prodMk_nhds hy) start⟩
  have pos : ∀ᶠ n in atTop, 0 < g b (y n) := by
    filter_upwards [hs.eventually_lt_const hab,start,law] with n sn hpos hlaw
    exact persists sn.le hlaw hpos
  have hnon : 0 ≤ g b p :=
    ge_of_tendsto (hc.tendsto.comp hy) (pos.mono fun _ h => h.le)
  have hb : 0 < g b p := by
    apply lt_of_le_of_ne hnon
    intro h
    have second : edge g b p :=
      ⟨h.symm,mem_closure_of_tendsto (tendsto_const_nhds.prodMk_nhds hy) pos⟩
    exact hab.ne (unique a b orig second)
  exact hc.tendsto.eventually (isOpen_Ioi.eventually_mem hb)

/-- First exit when traced backwards from b. No uniqueness of all zeros
of the deformed graph on an arbitrary longer interval is presumed. -/
theorem first_exit {d : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ContinuousOn d (Icc a b)) (ha : d a < 0) (hb : 0 < d b) :
    ∃ c ∈ Ioo a b, d c = 0 ∧ ∀ x ∈ Ioc c b, 0 < d x := by
  let Z := Icc a b ∩ d ⁻¹' ({0} : Set ℝ)
  have compact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hab.le hd (show (0:ℝ) ∈ Icc (d a) (d b)
    from ⟨ha.le,hb.le⟩)
  obtain ⟨c,hc,hmax⟩ := compact.exists_isMaxOn ⟨s,hs,he⟩ continuous_id.continuousOn
  have eq : d c = 0 := hc.2
  have lo := lt_of_le_of_ne hc.1.1 (fun h => ha.ne (by rw [h,eq]))
  have hi := lt_of_le_of_ne hc.1.2 (fun h => hb.ne (by rw [← h,eq]))
  refine ⟨c,⟨lo,hi⟩,eq,?_⟩
  intro x hx
  by_contra! h
  have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc_left (lo.trans hx.1).le
  obtain ⟨u,hu,heq⟩ := intermediate_value_Icc hx.2 (hd.mono hsub)
    (show (0:ℝ) ∈ Icc (d x) (d b) from ⟨h,hb.le⟩)
  exact not_le.mpr (hx.1.trans_le hu.1) (hmax (show u ∈ Z from ⟨hsub hu,heq⟩))


/-- The actual disjoint saturations of the connected new edge components,
if open and covering, are precisely the connected components of the sheet.
Does not assume a priori that the individual generators are complete. -/
theorem saturation_count {X : Type*} [TopologicalSpace X] {I : Type*}
    (U : I → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsConnected (U i))
    (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (cover : ∀ x : X, ∃ i, x ∈ U i) :
    ∃ e : I ≃ ConnectedComponents X, ∀ i x, x ∈ U i ↔ ConnectedComponents.mk x = e i := by
  classical
  choose p hp using fun i => (hc i).nonempty
  let f (i : I) := ConnectedComponents.mk (p i)
  have eq (i : I) : U i = connectedComponent (p i) := by
    refine ((hc i).isPreconnected.subset_connectedComponent (hp i)).antisymm ?_
    let V := ⋃ j ∈ ({i} : Set I)ᶜ, U j
    have hv : IsOpen V := isOpen_biUnion (fun j _ => ho j)
    have hdis : Disjoint (U i) V := by
      apply disjoint_left.mpr
      intro x hx hx'
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx'
      have hne : j ≠ i := hj
      exact disjoint_left.mp (hd hne) hxj hx
    have hsub : connectedComponent (p i) ⊆ U i ∪ V := by
      intro x _
      obtain ⟨j,hj⟩ := cover x
      by_cases h : j = i
      · exact Or.inl (h ▸ hj)
      exact Or.inr (mem_iUnion₂.mpr ⟨j,h,hj⟩)
    exact isPreconnected_connectedComponent.subset_left_of_subset_union
      (ho i) hv hdis hsub ⟨p i,mem_connectedComponent,hp i⟩
  have iff_mem (i : I) (x : X) : x ∈ U i ↔ ConnectedComponents.mk x = f i := by
    rw [eq,ConnectedComponents.coe_eq_coe,connectedComponent_eq_iff_mem]
  have inj : Injective f := by
    intro i j h
    by_contra hne
    exact disjoint_left.mp (hd hne) (hp i) ((iff_mem j _).mpr h)
  have sur : Surjective f := by
    intro c
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i,hi⟩ := cover x
    exact ⟨i,((iff_mem i x).mp hi).symm⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,iff_mem⟩

#print axioms persists
#print axioms transverse_disk
#print axioms first_exit
#print axioms saturation_count
end
end C30RAuditCoverage
