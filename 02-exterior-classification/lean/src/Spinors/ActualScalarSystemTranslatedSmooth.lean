import integration_tod3.SpinActualScalarSystemSmooth
import integration_tod3.SpinActualChartTranslation

/-! The physical C30R chart may always be centered inside the
auxiliary unit cube by an exact affine translation. This removes
the temporary interior-cell presentation hypothesis from the
local smoothness theorem and transports the same representative back. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function MeasureTheory SpinCompactness TopologicalSpace
open scoped ContDiff ENNReal BigOperators
noncomputable section

def actualScalarDivergenceSystem_restrict
    {ι : Type*} [Fintype ι] {Ω U : Opens CubePoint} {A : Fin 3→Fin 3→CubePoint→ℝ}
    (S : ActualScalarDivergenceSystem ι Ω A) (H : (U : Set CubePoint)⊆Ω) :
    ActualScalarDivergenceSystem ι U A where
  u := S.u
  Z := S.Z
  F := S.F
  mu i := (S.mu i).mono_measure (Measure.restrict_mono H le_rfl)
  zSmooth := S.zSmooth
  fSmooth := S.fSmooth
  equation i p hp := S.equation i p ⟨hp.1,hp.2.1,hp.2.2.trans H⟩

def actualScalarDivergenceSystem_translate
    {ι : Type*} [Fintype ι] {Ω : Opens CubePoint}
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (S : ActualScalarDivergenceSystem ι Ω A) (a : CubePoint) :
    ActualScalarDivergenceSystem ι (translatedCubeOpen Ω a) (fun i j x=>A i j (x+a)) where
  u := fun i x=>S.u i (x+a)
  Z := fun i j x=>S.Z i j (x+a)
  F := fun k i j x=>S.F k i j (x+a)
  mu i := (S.mu i).comp_measurePreserving (actualCubeTranslate_restricted_measurePreserving Ω a)
  zSmooth i j := (S.zSmooth i j).comp (contDiff_id.add contDiff_const)
  fSmooth k i j := (S.fSmooth k i j).comp (contDiff_id.add contDiff_const)
  equation i := actualCube_translated_weak_divergence Ω a A hA (S.u i)
    (actualScalarRow (S.Z i) S.u) (fun k=>actualScalarRow (S.F k i) S.u) (S.equation i)

def actualCellMidpoint : CubePoint := (((1/2:ℝ),(1/2:ℝ)),(1/2:ℝ))

theorem actualCellMidpoint_in_open : actualCellMidpoint∈actualOpenUnitCube := by
  change (((1/2:ℝ)∈Ioo 0 1) ∧ ((1/2:ℝ)∈Ioo 0 1)) ∧ ((1/2:ℝ)∈Ioo 0 1)
  norm_num [mem_Ioo]

set_option maxHeartbeats 1600000 in
theorem actual_scalar_system_smooth_any_chart_point
    {ι : Type*} [Fintype ι]
    (Ω : Opens CubePoint) (x : CubePoint) (xΩ : x∈Ω)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (sA : ∀ y∈Ω,∀ i j,A i j y=A j i y)
    (κ : ℝ) (κ₀ : 0<κ)
    (ell : ∀ y∈Ω,∀ v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j y) v)
    (S : ActualScalarDivergenceSystem ι Ω A) (b : ι) :
    ∃ W : Opens CubePoint,x∈W ∧ (W : Set CubePoint)⊆Ω ∧
      ∃ q : CubePoint→ℝ,ContDiffOn ℝ ∞ q W ∧ q=ᵐ[cubeLebesgue.restrict W] S.u b := by
  let m := actualCellMidpoint
  let a := x-m
  have mx : m+a=x := by dsimp [a]; abel
  let Ω' := translatedCubeOpen Ω a
  let U : Opens CubePoint := ⟨(Ω' : Set CubePoint)∩actualOpenUnitCube,
    Ω'.isOpen.inter actualOpenUnitCube.isOpen⟩
  have mU : m∈U := by
    refine ⟨?_ ,actualCellMidpoint_in_open⟩
    change m+a∈Ω
    rwa [mx]
  let A' := fun i j y=>A i j (y+a)
  let S' := actualScalarDivergenceSystem_restrict (actualScalarDivergenceSystem_translate A hA S a)
    (show (U : Set CubePoint)⊆Ω' from inter_subset_left)
  have cA' (i j : Fin 3) : ContDiff ℝ ∞ (A' i j) := (hA i j).comp (contDiff_id.add contDiff_const)
  have sA' (y : CubePoint) (hy : y∈U) : ∀ i j,A' i j y=A' j i y := sA (y+a) hy.1
  have eA' (y : CubePoint) (hy : y∈U) (v : Fin 3→ℝ) :
      κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A' i j y) v := ell (y+a) hy.1 v
  obtain ⟨V,mV,VU,q,hq,Q⟩ := actual_scalar_system_smooth_rep_at U m mU inter_subset_right
    A' cA' sA' κ κ₀ eA' S' b
  let W := translatedCubeOpen V (-a)
  have xW : x∈W := by
    change x+(-a)∈V
    have E : x+(-a)=m := by rw [←mx,add_neg_cancel_right]
    rwa [E]
  have WΩ : (W : Set CubePoint)⊆Ω := by
    intro y hy
    have t : (y+(-a))+a∈Ω := (VU hy).1
    change y∈Ω
    simpa only [add_assoc,neg_add_cancel,add_zero] using t
  let r := fun y=>q (y+(-a))
  have rC : ContDiffOn ℝ ∞ r W := hq.comp
    ((contDiff_id.add contDiff_const).contDiffOn) (fun _ hy=>hy)
  have MP := actualCubeTranslate_restricted_measurePreserving V (-a)
  have E := MP.quasiMeasurePreserving.ae Q
  refine ⟨W,xW,WΩ,r,rC,?_⟩
  exact E.mono (fun y h=>by
    change q (y+(-a))=S.u b ((y+(-a))+a) at h
    simpa only [add_assoc,neg_add_cancel,add_zero,r] using h)

#print axioms actualScalarDivergenceSystem_translate
#print axioms actual_scalar_system_smooth_any_chart_point
end
end EMClassification.Tod3.SpinWeak
