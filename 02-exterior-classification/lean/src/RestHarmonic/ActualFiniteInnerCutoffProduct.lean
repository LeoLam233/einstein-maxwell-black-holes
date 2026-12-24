import integration_tod3.RestActualInnerCollarCompanionCost
import integration_tod3.RestActualInnerLapseTrueCaccioppoliSequence

/-! Finite simultaneous end cutoffs. The product is compactly
supported by the actual compact complement of the chosen deeper
tails. Each individual inner flux pairing is integrable on its
own compact band, even though the individual cutoff itself need
not be compactly supported on the other ends. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory Tod4 SpinClifford Recovery
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem rest_mass_actual_finite_product_cutoff_smooth_and_compact
    {Y I : Type*} [TopologicalSpace Y] [T2Space Y] {A : ActualSpatialMetricAtlas Y}
    (s : Finset I) (u : I→Y→ℝ) (K : Set Y) (Kc : IsCompact K)
    (smooth : ∀ i∈s,restActualSpatialWrittenSmooth A (u i))
    (deep : ∀ x∉K,∃ i∈s,u i x=0) :
    restActualSpatialWrittenSmooth A (fun x=>∏ i∈s,u i x) ∧
      HasCompactSupport (fun x=>∏ i∈s,u i x) := by
  classical
  refine ⟨?_,?_⟩
  · clear deep Kc
    intro p
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact contDiffOn_const
    | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (smooth i (Finset.mem_insert_self _ _) p).mul
        (ih (fun j hj=>smooth j (Finset.mem_insert_of_mem hj)))
  · apply Kc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ Kc.isClosed
    intro x hx
    by_contra H
    obtain ⟨i,hi,zero⟩ := deep x H
    exact hx (Finset.prod_eq_zero hi zero)

theorem RestMassActualEscapingCollar.written_coordinate_continuous_at_actual_point
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (P : RestMassActualEscapingCollar A) (x : Y) (hx : x∈P.U) :
    ContinuousAt P.σ x := by
  let e := A.chart x
  let y := e x
  have X : x∈e.source := A.memSource x
  have t : y∈e.target := e.map_source X
  have kc : (e.symm y)∈P.U := by change e.symm (e x)∈P.U; rwa [e.left_inv X]
  have Q := (P.localSmooth x y t kc).continuousAt
  have E : ContinuousAt e x := e.continuousOn.continuousAt (e.open_source.mem_nhds X)
  have H : (P.σ ∘ e.symm) ∘ e=ᶠ[𝓝 x] P.σ :=
    (e.open_source.eventually_mem X).mono (fun q h=>congrArg P.σ (e.left_inv h))
  exact (Q.comp E).congr H

theorem RestMassActualEscapingCollar.exhaustion_cut_zero_deep_and_local_const_off_band
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (P : RestMassActualEscapingCollar A) (n : ℕ) :
    let a := P.base+(n:ℝ)
    let B := {x : Y | x∈P.U ∧ P.σ x∈Icc a (a+1)}
    (∀ x∈P.U,a+1≤P.σ x→P.exhaustionCut n x=0) ∧
    ∀ x∉B,∃ k : ℝ,P.exhaustionCut n=ᶠ[𝓝 x](fun _=>k) := by
  intro a B
  have ab : a<a+1 := lt_add_of_pos_right _ zero_lt_one
  have a0 : P.base-1≤a := by
    unfold a
    linarith only [show 0≤(n:ℝ) from Nat.cast_nonneg n]
  have Z (x : Y) (hx : x∈P.U) (r : a+1≤P.σ x) : P.exhaustionCut n x=0 := by
    have E : P.exhaustionCut n x=1-actualMPRadialRise a (a+1) (P.σ x) := ite_eq_left hx
    rw [E,actual_MP_rise_one a (a+1) (P.σ x) ab r,sub_self]
  refine ⟨Z,?_⟩
  intro x hx
  by_cases low : x∈{q | q∈P.U ∧ a≤P.σ q}
  · have h : a+1<P.σ x := lt_of_not_ge (fun h=>hx ⟨low.1,low.2,h⟩)
    refine ⟨0,?_⟩
    filter_upwards [P.openU.eventually_mem low.1,
      (P.written_coordinate_continuous_at_actual_point x low.1).eventually (Ioi_mem_nhds h)] with q qu qr
    exact Z q qu (le_of_lt qr)
  · refine ⟨1,?_⟩
    change P.paste (fun r=>1-actualMPRadialRise a (a+1) r) 1=ᶠ[𝓝 x](fun _=>1)
    apply P.paste_is_locally_constant_below_band _ a 1 a0 _ x low
    intro r hr
    rw [actual_MP_rise_zero a (a+1) r ab hr.le,sub_zero]

theorem RestMassActualEscapingCollar.inner_pairing_integrable
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [SecondCountableTopology Y] [T2Space Y] [LocallyCompactSpace Y]
    {A : ActualSpatialMetricAtlas Y} (P : RestMassActualEscapingCollar A)
    (D : RestActualSpatialDivergenceField A) (n : ℕ) :
    Integrable (D.pairing (P.exhaustionCut n)) A.volume := by
  let a := P.base+(n:ℝ)
  let B := {x : Y | x∈P.U ∧ P.σ x∈Icc a (a+1)}
  have a0 : P.base-1≤a := by
    unfold a
    linarith only [show 0≤(n:ℝ) from Nat.cast_nonneg n]
  have C : IsCompact B := P.compactBand a (a+1) a0 (le_add_of_nonneg_right zero_le_one)
  have H : HasCompactSupport (D.pairing (P.exhaustionCut n)) := by
    apply C.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ C.isClosed
    intro x hx
    by_contra h
    obtain ⟨k,eq⟩ := (P.exhaustion_cut_zero_deep_and_local_const_off_band n).2 x h
    exact hx (D.pairing_zero_of_locally_constant _ x k eq)
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  have S := P.exhaustion_cutoff_geometry
  exact (D.pairing_continuous (P.exhaustionCut n) (S.2.2.1 n)).integrable_of_hasCompactSupport H

#print axioms rest_mass_actual_finite_product_cutoff_smooth_and_compact
#print axioms RestMassActualEscapingCollar.written_coordinate_continuous_at_actual_point
#print axioms RestMassActualEscapingCollar.exhaustion_cut_zero_deep_and_local_const_off_band
#print axioms RestMassActualEscapingCollar.inner_pairing_integrable
end
end EMClassification.Tod3.RestHarmonic
