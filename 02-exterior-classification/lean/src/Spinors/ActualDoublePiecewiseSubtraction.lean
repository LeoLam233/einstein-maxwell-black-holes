import integration_tod3.PairedFluxActualGlobalDoubleLocalBook
import integration_tod3.SpinActualSamePhysicalCutoffBook

/-! C30R L4927: subtract the scalar switch on the actual section
from the spin identity on its actual smooth double. The scalar
divergence may be represented as zero off the original half;
the seam is handled by the local physical book, not by using
a fictitious smooth extension of a switched coefficient. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def actualDoubleSwitchedPairing (j : M→SpaceModel) (c : M→ℝ) (x : M) : ℝ :=
  (fderiv ℝ (c ∘ (A.chart x).symm) (A.chart x x)) (j x)

def actualDoubleSwitchedBulk (d : M→ℝ) (J : RestActualSpatialDivergenceField A)
    (src : M→ℝ) (x : M) : ℝ :=
  src x+J.divergence x-d x

def actualDoubleCutoffSpinSwitchDifference
    (j : M→SpaceModel) (J : RestActualSpatialDivergenceField A) (c : M→ℝ) (x : M) : ℝ :=
  actualDoubleSwitchedPairing (A:=A) j c x-J.pairing c x

theorem actual_double_physical_spin_scalar_subtraction_compact
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [T2Space M] [SecondCountableTopology M]
    [NormalSpace M] [SigmaCompactSpace M] [LocallyCompactSpace M]
    [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]
    (d : M→ℝ) (j : M→SpaceModel) (B : ActualPiecewiseSwitchPhysicalLocalBook (A:=A) d j)
    (J : RestActualSpatialDivergenceField A) (src c : M→ℝ)
    (cs : restActualSpatialWrittenSmooth A c) (cK : HasCompactSupport c)
    (source : Integrable (fun x=>c x*src x) A.volume)
    (pairing : Integrable (actualDoubleSwitchedPairing (A:=A) j c) A.volume)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ) :
    Integrable (fun x=>c x*actualDoubleSwitchedBulk d J src x) A.volume ∧
      (∫ x,c x*actualDoubleSwitchedBulk d J src x ∂A.volume)=
      (∫ x,c x*src x ∂A.volume)+
      (∫ x,actualDoubleCutoffSpinSwitchDifference j J c x ∂A.volume) := by
  let j' := (J.cutoff c cs).divergence
  let d' := actualPiecewiseSwitchedWeightedAt (A:=A) d j c
  let t := actualDoubleCutoffSpinSwitchDifference j J c
  let s := fun x=>c x*src x
  have j0 : (∫ x,j' x ∂A.volume)=0 := J.native_global_compact_test compatible c cs cK
  obtain ⟨di,d0⟩ := actual_global_piecewise_double_physical_compact_switch d j B compatible c cs cK
  obtain ⟨ji,pi⟩ := actual_real_vector_test_integrable J c cs cK
  have ti : Integrable t A.volume := pairing.sub pi
  have S : (fun x=>c x*actualDoubleSwitchedBulk d J src x)=
      (fun x=>s x+j' x-d' x+t x) := by
    funext x
    change c x*(src x+J.divergence x-d x)=
      c x*src x+(c x*J.divergence x+J.pairing c x)-
        (c x*d x+actualDoubleSwitchedPairing (A:=A) j c x)+
        (actualDoubleSwitchedPairing (A:=A) j c x-J.pairing c x)
    ring
  rw [S]
  have si : Integrable s A.volume := source
  change Integrable j' A.volume at ji
  change Integrable d' A.volume at di
  change (∫ x,d' x ∂A.volume)=0 at d0
  refine ⟨((si.add ji).sub di).add ti,?_⟩
  change (∫ x,s x+j' x-d' x+t x ∂A.volume)=(∫ x,s x ∂A.volume)+(∫ x,t x ∂A.volume)
  calc
    _=(∫ x,s x+j' x-d' x ∂A.volume)+(∫ x,t x ∂A.volume) :=
      integral_add ((si.add ji).sub di) ti
    _=((∫ x,s x+j' x ∂A.volume)-(∫ x,d' x ∂A.volume))+(∫ x,t x ∂A.volume) :=
      congrArg (fun u : ℝ=>u+(∫ x,t x ∂A.volume)) (integral_sub (si.add ji) di)
    _=((∫ x,s x ∂A.volume)+(∫ x,j' x ∂A.volume)-(∫ x,d' x ∂A.volume))+
        (∫ x,t x ∂A.volume) :=
      congrArg (fun u : ℝ=>u-(∫ x,d' x ∂A.volume)+(∫ x,t x ∂A.volume)) (integral_add si ji)
    _=_ := by rw [j0,d0,add_zero,sub_zero]

#print axioms actual_double_physical_spin_scalar_subtraction_compact
end
end EMClassification.Tod3.SwitchedFlux
