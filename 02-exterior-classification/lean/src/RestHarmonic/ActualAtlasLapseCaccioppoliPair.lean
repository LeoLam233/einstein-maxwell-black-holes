import integration_tod3.RestActualNativeLapseCaccioppoliAlgebra
import integration_tod3.RestActualAtlasLapseEnergy

/-! The actual original lapse current reads the native inverse
quadratic forms in its own chart. This is the same tensor
contraction used in the compact physical Stokes identity. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function MeasureTheory Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false

def restMassActualAtlasCotangent {Y : Type*} [TopologicalSpace Y]
    (A : ActualSpatialMetricAtlas Y) (u : Y→ℝ) (x : Y) (i : Ix3) : ℝ :=
  normCutSpatialPartial (u ∘ (A.chart x).symm) (A.chart x x) i

def restMassActualAtlasCotangentNormSq {Y : Type*} [TopologicalSpace Y]
    (A : ActualSpatialMetricAtlas Y) (u : Y→ℝ) (x : Y) : ℝ :=
  spinPhysicalQuadratic (A.metric x (A.chart x x))⁻¹ (restMassActualAtlasCotangent A u x)

theorem rest_mass_actual_atlas_lapse_energy_native_cutoff_book
    {Y : Type*} [TopologicalSpace Y] (A : ActualSpatialMetricAtlas Y)
    (N Q : Y→ℝ) (Ns : restActualSpatialWrittenSmooth A N) (N0 : ∀ x,0<N x) (x : Y) :
    restMassActualAtlasLapseEnergy A N Q x=restMassActualAtlasCotangentNormSq A N x+(N x)^2*Q x := by
  rw [rest_mass_actual_atlas_lapse_energy_reads_native A N Q Ns x x (A.memSource x) (N0 x)]
  let e := A.chart x
  let z := e x
  let u := N ∘ e.symm
  change (∑ i : Ix3,normCutSpatialPartial u z i*restMassNativeGradient (A.metric x) u z i)+
      (N (e.symm (e x)))^2*Q (e.symm (e x))=_
  rw [e.left_inv (A.memSource x)]
  unfold restMassActualAtlasCotangentNormSq restMassActualAtlasCotangent
    restMassNativeGradient spinPhysicalQuadratic
  simp only [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by
    change normCutSpatialPartial u z i*((A.metric x z)⁻¹ i j*normCutSpatialPartial u z j)=_
    ring))

theorem rest_mass_actual_atlas_lapse_pairing_same_inverse
    {Y : Type*} [TopologicalSpace Y] (A : ActualSpatialMetricAtlas Y)
    (N Q : Y→ℝ) (Ns : restActualSpatialWrittenSmooth A N) (Qc : Continuous Q) (N0 : ∀ x,0<N x)
    (hS : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (J : ∀ p y,y∈(A.chart p).target→
      restMassNativeLapseLaplacian (A.metric p) (N ∘ (A.chart p).symm) y=
        Q ((A.chart p).symm y)*N ((A.chart p).symm y))
    (u : Y→ℝ) (x : Y) :
    (restMassActualAtlasPhysicalLapseDivergence A N Q Ns Qc N0 hS J).pairing u x =
      N x*restMassNativeLapseInversePair (A.metric x (A.chart x x))⁻¹
        (restMassActualAtlasCotangent A u x) (restMassActualAtlasCotangent A N x) := by
  let e := A.chart x
  let z := e x
  let a := u ∘ e.symm
  let b := N ∘ e.symm
  let V := restMassActualAtlasLapseCurrent A N x z
  have C : b z=N x := congrArg N (e.left_inv (A.memSource x))
  change fderiv ℝ a z V=_
  have X := congrArg (fderiv ℝ a z) (sum_smul_endUnitAxis V)
  simp only [map_sum,map_smul,smul_eq_mul] at X
  rw [←X]
  unfold restMassNativeLapseInversePair restMassActualAtlasCotangent
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (b z*(∑ j : Ix3,(A.metric x z)⁻¹ i j*normCutSpatialPartial b z j))*
      normCutSpatialPartial a z i=_
  rw [C]
  simp only [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _=>by ring)

theorem RestActualSpatialDivergenceField.pairing_square_actual_written
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}
    (D : RestActualSpatialDivergenceField A) (η : Y→ℝ)
    (ηs : restActualSpatialWrittenSmooth A η) (x : Y) :
    D.pairing (fun y=>η y*η y) x=2*η x*D.pairing η x := by
  let e := A.chart x
  let z := e x
  let f := η ∘ e.symm
  let v := D.vector x z
  have xT := e.map_source (A.memSource x)
  have F := (((ηs x) z xT).contDiffAt (e.open_target.mem_nhds xT)).differentiableAt (by simp)
  have J : fderiv ℝ (fun y=>f y*f y) z=f z • fderiv ℝ f z+f z • fderiv ℝ f z :=
    (F.hasFDerivAt.mul F.hasFDerivAt).fderiv
  have X : f z=η x := congrArg η (e.left_inv (A.memSource x))
  change fderiv ℝ (fun y=>f y*f y) z v=2*η x*fderiv ℝ f z v
  rw [J]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,X]
  ring

#print axioms rest_mass_actual_atlas_lapse_energy_native_cutoff_book
#print axioms rest_mass_actual_atlas_lapse_pairing_same_inverse
#print axioms RestActualSpatialDivergenceField.pairing_square_actual_written
end
end EMClassification.Tod3.RestHarmonic
