import integration_tod3.RestActualMassInnerCutoffProfiles
import integration_tod3.RestActualAtlasLapseCaccioppoliPair
import integration_tod3.RestActualOneEndLapseEnergy

/-! The actual original inner collar supplies one escaping
coordinate. Its real cutoffs paste smoothly to the ambient
spatial section, independently of how that collar is embedded.
This records the genuine seam requirements used in the mass
exhaustion, not additional boundary conditions on N. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Recovery
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

structure RestMassActualEscapingCollar {Y : Type*} [TopologicalSpace Y]
    (A : ActualSpatialMetricAtlas Y) where
  U : Set Y
  openU : IsOpen U
  σ : Y→ℝ
  base : ℝ
  localSmooth : ∀ p y,y∈(A.chart p).target→(A.chart p).symm y∈U→
    ContDiffAt ℝ ∞ (σ ∘ (A.chart p).symm) y
  closedTail : ∀ a,base-1≤a→IsClosed {x | x∈U ∧ a≤σ x}
  compactBand : ∀ a b : ℝ,base-1≤a→a≤b→IsCompact {x | x∈U ∧ σ x∈Icc a b}

def RestMassActualEscapingCollar.paste
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (P : RestMassActualEscapingCollar A) (ψ : ℝ→ℝ) (b : ℝ) (x : Y) : ℝ := by
  classical
  exact if x∈P.U then ψ (P.σ x) else b

theorem RestMassActualEscapingCollar.paste_is_locally_constant_below_band
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (P : RestMassActualEscapingCollar A) (ψ : ℝ→ℝ) (a b : ℝ) (a0 : P.base-1≤a)
    (below : ∀ s<a,ψ s=b) (x : Y) (hx : x∉{y | y∈P.U ∧ a≤P.σ y}) :
    P.paste ψ b=ᶠ[𝓝 x](fun _=>b) := by
  have U : ∀ᶠ y in 𝓝 x,y∉{w | w∈P.U ∧ a≤P.σ w} :=
    (P.closedTail a a0).isOpen_compl.mem_nhds hx
  filter_upwards [U] with y hy
  by_cases h : y∈P.U
  · rw [show P.paste ψ b y=ψ (P.σ y) from ite_eq_left h]
    exact below _ (lt_of_not_ge (fun t=>hy ⟨h,t⟩))
  · exact ite_eq_right h

theorem RestMassActualEscapingCollar.paste_written_smooth
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (P : RestMassActualEscapingCollar A) (ψ : ℝ→ℝ) (a b : ℝ) (a0 : P.base-1≤a)
    (smooth : ContDiff ℝ ∞ ψ) (below : ∀ s<a,ψ s=b) :
    restActualSpatialWrittenSmooth A (P.paste ψ b) := by
  intro p y hy
  let e := A.chart p
  let x := e.symm y
  have E : Tendsto e.symm (𝓝 y) (𝓝 x) :=
    (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hy)).tendsto
  by_cases hx : x∈P.U
  · have C := smooth.contDiffAt.comp y (P.localSmooth p y hy hx)
    have H : (P.paste ψ b ∘ e.symm)=ᶠ[𝓝 y](ψ ∘ P.σ ∘ e.symm) :=
      (E.eventually (P.openU.mem_nhds hx)).mono (fun z hz=>ite_eq_left hz)
    exact (C.congr_of_eventuallyEq H).contDiffWithinAt
  · have J := P.paste_is_locally_constant_below_band ψ a b a0 below x (fun q=>hx q.1)
    have H : (P.paste ψ b ∘ e.symm)=ᶠ[𝓝 y](fun _=>b) := J.comp_tendsto E
    exact (contDiffAt_const.congr_of_eventuallyEq H).contDiffWithinAt

def RestMassActualEscapingCollar.exhaustionCut
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (P : RestMassActualEscapingCollar A) (n : ℕ) : Y→ℝ :=
  let a := P.base+(n:ℝ)
  P.paste (fun s=>1-actualMPRadialRise a (a+1) s) 1

def RestMassActualEscapingCollar.bandCompanion
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (P : RestMassActualEscapingCollar A) (n : ℕ) : Y→ℝ :=
  let a := P.base+(n:ℝ)
  P.paste (fun s=>actualMPRadialRise (a-1) a s*(1-actualMPRadialRise (a+1) (a+2) s)) 0

theorem RestMassActualEscapingCollar.exhaustion_cutoff_geometry
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {A : ActualSpatialMetricAtlas Y}
    (P : RestMassActualEscapingCollar A) :
    let K := fun n : ℕ=>{x | x∈P.U ∧ P.base+(n:ℝ)≤P.σ x}
    (∀ n,IsClosed (K n)) ∧ (∀ n x,x∉K n→P.exhaustionCut n x=1) ∧
    (∀ n,restActualSpatialWrittenSmooth A (P.exhaustionCut n)) ∧
    (∀ n x,0≤P.exhaustionCut n x ∧ P.exhaustionCut n x≤1) ∧
    (∀ i j,i≤j→∀ x,P.exhaustionCut i x≤P.exhaustionCut j x) ∧
    (∀ x,∃ n,P.exhaustionCut n x=1) := by
  intro K
  have A0 (n : ℕ) : P.base-1≤P.base+(n:ℝ) := by linarith only [show 0≤(n:ℝ) from Nat.cast_nonneg n]
  have hAbove (n : ℕ) : P.base+(n:ℝ)<P.base+(n:ℝ)+1 := lt_add_of_pos_right _ zero_lt_one
  have Hbelow (n : ℕ) (s : ℝ) (hs : s<P.base+(n:ℝ)) :
      1-actualMPRadialRise (P.base+(n:ℝ)) (P.base+(n:ℝ)+1) s=1 := by
    rw [actual_MP_rise_zero _ _ _ (hAbove n) hs.le,sub_zero]
  refine ⟨fun n=>P.closedTail _ (A0 n),?_,?_,?_,?_,?_⟩
  · intro n x hx
    exact (P.paste_is_locally_constant_below_band _ _ _ (A0 n) (Hbelow n) x hx).eq_of_nhds
  · intro n
    exact P.paste_written_smooth _ _ _ (A0 n)
      (contDiff_const.sub (actual_MP_rise_smooth _ _)) (Hbelow n)
  · intro n x
    by_cases hx : x∈P.U
    · let a := P.base+(n:ℝ)
      let b := a+1
      let r := P.σ x
      have L := actual_MP_rise_mono a b (hAbove n) (min_le_right a r)
      have R := actual_MP_rise_mono a b (hAbove n) (le_max_right b r)
      rw [actual_MP_rise_zero a b _ (hAbove n) (min_le_left a r)] at L
      rw [actual_MP_rise_one a b _ (hAbove n) (le_max_left b r)] at R
      have J : P.exhaustionCut n x=1-actualMPRadialRise a b r := ite_eq_left hx
      rw [J]
      exact ⟨sub_nonneg.mpr R,sub_le_self _ L⟩
    · have J : P.exhaustionCut n x=1 := ite_eq_right hx
      rw [J]
      exact ⟨zero_le_one,le_rfl⟩
  · intro i j ij x
    by_cases hx : x∈P.U
    · let r := P.σ x
      have E (n : ℕ) : P.exhaustionCut n x=
        1-Real.smoothTransition (r-(P.base+(n:ℝ))) := by
        unfold exhaustionCut paste
        rw [ite_eq_left hx]
        unfold actualMPRadialRise
        rw [show P.base+(n:ℝ)+1-(P.base+(n:ℝ))=1 by ring]
        simp only [div_one,r]
      rw [E i,E j]
      have I : P.base+(i:ℝ)≤P.base+(j:ℝ) := add_le_add le_rfl (Nat.cast_le.mpr ij)
      exact sub_le_sub_left (Real.smoothTransition.monotone (sub_le_sub_left I r)) 1
    · rw [show P.exhaustionCut i x=1 from ite_eq_right hx,show P.exhaustionCut j x=1 from ite_eq_right hx]
  · intro x
    by_cases hx : x∈P.U
    · obtain ⟨n,H⟩ := exists_nat_gt (P.σ x-P.base)
      have Q : P.σ x<P.base+(n:ℝ) := by linarith
      exact ⟨n,(show P.exhaustionCut n x=_ from ite_eq_left hx).trans (Hbelow n _ Q)⟩
    · exact ⟨0,ite_eq_right hx⟩

#print axioms RestMassActualEscapingCollar.paste_is_locally_constant_below_band
#print axioms RestMassActualEscapingCollar.paste_written_smooth
#print axioms RestMassActualEscapingCollar.exhaustion_cutoff_geometry
end
end EMClassification.Tod3.RestHarmonic
