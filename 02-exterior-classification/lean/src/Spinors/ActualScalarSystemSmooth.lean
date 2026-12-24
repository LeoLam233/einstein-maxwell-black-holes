import integration_tod3.SpinActualFiniteDiracJetTower
import integration_tod3.SpinActualFiniteJetCutoff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Complete local C30R scalar-system smoothness on the actual
unit-cell chart. Each order uses a suitably chosen nearby compact
cutoff, but the continuous representative is independent of those
choices by their exact local a.e. reads and positive open-set
Lebesgue measure. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter MeasureTheory SpinCompactness TopologicalSpace
open scoped ContDiff ENNReal BigOperators Topology
noncomputable section

set_option maxHeartbeats 1500000 in
theorem actual_scalar_system_finite_order_rep_at
    {ι : Type*} [Fintype ι]
    (Ω : Opens CubePoint) (x : CubePoint) (xΩ : x∈Ω) (ΩQ : (Ω : Set CubePoint)⊆actualOpenUnitCube)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (sA : ∀ y∈Ω,∀ i j,A i j y=A j i y)
    (κ : ℝ) (κ₀ : 0<κ)
    (ell : ∀ y∈Ω,∀ v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j y) v)
    (S : ActualScalarDivergenceSystem ι Ω A) (a : ι) (n : ℕ) :
    ∃ W : Opens CubePoint,x∈W ∧ (W : Set CubePoint)⊆Ω ∧
      ∃ q : CubePoint→ℝ,ContDiff ℝ n q ∧ q=ᵐ[cubeLebesgue.restrict W] S.u a := by
  let N := n+3
  obtain ⟨U,xU,UΩ,⟨J⟩⟩ := actual_finite_scalar_jets_at Ω x xΩ ΩQ A hA sA κ κ₀ ell S N
  obtain ⟨C⟩ := actual_spin_chart_cutoffs U x xU
  have WU : (C.W : Set CubePoint)⊆U := C.WV.trans C.VΩ
  have χtest : SmoothLocalTest U C.χ :=
    ⟨C.χsmooth,C.compactK.of_isClosed_subset (isClosed_tsupport _) C.χsupp,C.χsupp.trans (C.KV.trans C.VΩ)⟩
  let _ := J.finite
  let u : AxisWord→CubePoint→ℝ := fun w=>
    if h : w.length≤N then J.system.u (J.label ⟨w,h⟩ a) else 0
  have u₀ : u []=S.u a := by
    unfold u
    rw [dite_eq_left (by simp)]
    exact J.base a
  have uI (w : AxisWord) (hw : w.length≤N) : LocallyIntegrableOn (u w) U cubeLebesgue := by
    unfold u
    rw [dite_eq_left hw]
    exact locallyIntegrableOn_of_locallyIntegrable_restrict
      ((J.system.mu (J.label ⟨w,hw⟩ a)).locallyIntegrable (by norm_num))
  have d (i : Fin 3) (w : AxisWord) (hw : w.length<N) :
      TestedWeakDerivative cubeLebesgue U (cubeCoordinate i) (u w) (u (i::w)) := by
    unfold u
    have hd : (i::w).length≤N := Nat.succ_le_of_lt hw
    rw [dite_eq_left hw.le,dite_eq_left hd]
    exact J.derivative w i hw a
  obtain ⟨I,D⟩ := actual_localized_jet_write χtest N u uI d
  obtain ⟨q,hq,aeQ⟩ := actual_weak_chart_finite_smooth_representative n (actualLocalizedJet C.χ u) I D
  rw [actualLocalizedJet_base,u₀] at aeQ
  refine ⟨C.W,C.here,WU.trans UΩ,q,hq,?_⟩
  filter_upwards [ae_restrict_of_ae aeQ,ae_restrict_mem (μ:=cubeLebesgue) C.W.isOpen.measurableSet] with
    y hy hW
  change q y=C.χ y*S.u a y at hy
  rw [hy,C.χone y hW,one_mul]

theorem actual_scalar_system_smooth_rep_at
    {ι : Type*} [Fintype ι]
    (Ω : Opens CubePoint) (x : CubePoint) (xΩ : x∈Ω) (ΩQ : (Ω : Set CubePoint)⊆actualOpenUnitCube)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (sA : ∀ y∈Ω,∀ i j,A i j y=A j i y)
    (κ : ℝ) (κ₀ : 0<κ)
    (ell : ∀ y∈Ω,∀ v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j y) v)
    (S : ActualScalarDivergenceSystem ι Ω A) (a : ι) :
    ∃ W : Opens CubePoint,x∈W ∧ (W : Set CubePoint)⊆Ω ∧
      ∃ q : CubePoint→ℝ,ContDiffOn ℝ ∞ q W ∧ q=ᵐ[cubeLebesgue.restrict W] S.u a := by
  obtain ⟨W,hx,WΩ,q,hq,R⟩ :=
    actual_scalar_system_finite_order_rep_at Ω x xΩ ΩQ A hA sA κ κ₀ ell S a 0
  have cQ := contDiff_zero.mp hq
  refine ⟨W,hx,WΩ,q,?_ ,R⟩
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_infty.mpr
  intro n
  obtain ⟨V,hyV,VΩ,p,hp,P⟩ :=
    actual_scalar_system_finite_order_rep_at Ω y (WΩ hy) ΩQ A hA sA κ κ₀ ell S a n
  let O : Set CubePoint := (W : Set CubePoint)∩V
  have o : IsOpen O := W.isOpen.inter V.isOpen
  have Q₀ : q =ᵐ[cubeLebesgue.restrict O] S.u a :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left R
  have P₀ : p =ᵐ[cubeLebesgue.restrict O] S.u a :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right P
  have E : EqOn q p O := MeasureTheory.Measure.eqOn_of_ae_eq (Q₀.trans P₀.symm)
    cQ.continuousOn hp.continuous.continuousOn (by rw [o.interior_eq]; exact subset_closure)
  have H : ∀ᶠ z in 𝓝 y,z∈O := o.mem_nhds ⟨hy,hyV⟩
  exact hp.contDiffAt.congr_of_eventuallyEq (H.mono (fun _ h=>E h))

#print axioms actual_scalar_system_finite_order_rep_at
#print axioms actual_scalar_system_smooth_rep_at
end
end EMClassification.Tod3.SpinWeak
