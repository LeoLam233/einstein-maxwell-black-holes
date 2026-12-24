import DOC_ACTUAL_END_METRIC_READ_R3
import C30RTod5TheSameStationaryGraphFluxOrdersTheActualStrictBarrierAtItsTrueUpperContact
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_FLUX_DERIVATIVE_R4
import integration_tod3.SpinActualPositiveOrthonormalFrame

namespace EMClassification.Tod4
open Set Function Filter Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

local notation "Slope" => SpaceModel→L[ℝ]ℝ

/-- The actual stationary flux, in the same three coordinate columns and
with the same original four-dimensional volume density as the equation. -/
def c30rTod5StationaryFluxOfReadSlope
    (G : Cov2) (read : SpaceModel→SpaceTimeModel) (w : SpaceModel×Slope) : SpaceModel :=
  WithLp.toLp 2 (fun i : Ix3 =>
    stationaryGraphSpatialFlux G (fun _ j=>w.2 (endUnitAxis j)) (read w.1) i)

def c30rTod5ActualPositiveStationarySymbol
    (G : Cov2) (x : SpaceTimeModel) (p : Slope) : SpinRealMatrix :=
  let P := stationaryGraphPressure G (fun _ j=>p (endUnitAxis j)) x
  let Q := (G x)⁻¹
  let b (i : Ix3) := (∑ j : Ix3,Q i.succ j.succ*p (endUnitAxis j))-Q i.succ 0
  fun i j=>Real.sqrt (-(G x).det)/Real.sqrt P*
    (Q i.succ j.succ+b i*b j/P)

/-- Read the full spatial-slope derivative as the three actual spacetime
current derivatives, not as a differentiated proxy involving a different
clock, density, metric or four-dimensional pressure. -/
theorem c30rTod5_the_same_native_stationary_flux_reads_its_exact_physical_positive_symbol_in_every_spatial_slope_direction
    (G : Cov2) (read : SpaceModel→SpaceTimeModel) (q : SpaceModel) (p : Slope)
    (neg : (G (read q)).det<0) (sym : ((G (read q))⁻¹).transpose=(G (read q))⁻¹)
    (P : 0<stationaryGraphPressure G (fun _ j=>p (endUnitAxis j)) (read q))
    (K : SpaceModel×Slope→L[ℝ]SpaceModel)
    (KD : HasFDerivAt (c30rTod5StationaryFluxOfReadSlope G read) K (q,p))
    (ξ : Slope) (i : Ix3) :
    K ((0:SpaceModel),ξ) i=
      ∑ j,c30rTod5ActualPositiveStationarySymbol G (read q) p i j*ξ (endUnitAxis j) := by
  let b : SpaceModel := WithLp.toLp 2 (fun j : Ix3=>p (endUnitAxis j))
  let a : SpaceModel := WithLp.toLp 2 (fun j : Ix3=>ξ (endUnitAxis j))
  let line : ℝ→SpaceModel×Slope := fun t=>(q,p+t • ξ)
  have d : HasDerivAt line ((0:SpaceModel),ξ) 0 := by
    have R := ((hasDerivAt_id (0:ℝ)).smul_const ξ).const_add p
    have R' : HasDerivAt (fun t : ℝ=>p+t • ξ) ξ 0 := by
      change HasDerivAt (fun t : ℝ=>p+t • ξ) ((1:ℝ) • ξ) 0 at R
      simpa only [one_smul] using R
    exact (hasDerivAt_const (0:ℝ) q).prodMk R'
  have e : line 0=(q,p) := by simp only [line,zero_smul,add_zero]
  have dAt : HasFDerivAt (c30rTod5StationaryFluxOfReadSlope G read) K (line 0) := e.symm ▸ KD
  have h := dAt.comp_hasDerivAt 0 d
  let ev : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  have t := ev.hasFDerivAt.comp_hasDerivAt 0 h
  have readFun (s : ℝ) :
      ev (c30rTod5StationaryFluxOfReadSlope G read (line s))=
        stationaryGraphSpatialFlux G (actualFillingGraphDirectionalSlope b a s) (read q) i := by
    change stationaryGraphSpatialFlux G (fun _ j=>(p+s • ξ) (endUnitAxis j)) (read q) i=_
    have S : (fun (_ : SpaceTimeModel) (j : Ix3)=>(p+s • ξ) (endUnitAxis j)) =
        actualFillingGraphDirectionalSlope b a s := by
      funext x j
      change (p+s • ξ) (endUnitAxis j)=p (endUnitAxis j)+s*ξ (endUnitAxis j)
      simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    rw [S]
  have t' : HasDerivAt
      (fun s=>stationaryGraphSpatialFlux G (actualFillingGraphDirectionalSlope b a s) (read q) i)
      (K ((0:SpaceModel),ξ) i) 0 :=
    t.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s=>(readFun s).symm))
  have exactD := actualFilling_stationary_graph_flux_physical_derivative G (read q) b a i neg sym P
  have E := t'.unique exactD
  dsimp only at E
  rw [E]
  simp only [c30rTod5ActualPositiveStationarySymbol,b,a,WithLp.ofLp_toLp,Finset.mul_sum,mul_assoc]

/-- The positive symbol itself produces the covectors' actual three
coframe directions. This is the same strict-symbol positivity already proved
by the original perpendicular projection off the true timelike conormal.
The factor is just its Cholesky coframe, not another Lorentz, ADM, or field
datum. -/
theorem c30rTod5_the_same_native_positive_principal_matrix_factors_the_exact_original_stationary_slope_linear_map
    (G : Cov2) (read : SpaceModel→SpaceTimeModel) (q : SpaceModel) (p : Slope)
    (neg : (G (read q)).det<0) (sym : ((G (read q))⁻¹).transpose=(G (read q))⁻¹)
    (P : 0<stationaryGraphPressure G (fun _ j=>p (endUnitAxis j)) (read q))
    (K : SpaceModel×Slope→L[ℝ]SpaceModel)
    (KD : HasFDerivAt (c30rTod5StationaryFluxOfReadSlope G read) K (q,p))
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (c30rTod5ActualPositiveStationarySymbol G (read q) p) v) :
    let S := c30rTod5ActualPositiveStationarySymbol G (read q) p
    let w := fun j : Ix3=>WithLp.toLp 2 (fun i=>actualSpinCoframe S j i)
    ∀ ξ : Slope,K ((0:SpaceModel),ξ)=∑ j,ξ (w j) • w j := by
  intro S w
  have sy (i j : Ix3) : S i j=S j i := by
    have r : ((G (read q))⁻¹) i.succ j.succ=((G (read q))⁻¹) j.succ i.succ :=
      (congrArg (fun W : Matrix Ix4 Ix4 ℝ=>W i.succ j.succ) sym).symm
    dsimp only [S,c30rTod5ActualPositiveStationarySymbol]
    rw [r]
    ring
  let R := actualSpinCoframe S
  have Gr : R.transpose*R=S := (actual_spin_coframe_gram_positive S sy pos).1
  have ge (i k : Ix3) : S i k=∑ j,R j i*R j k :=
    (congrArg (fun A : SpinRealMatrix=>A i k) Gr).symm
  intro ξ
  have vals (j : Ix3) : ξ (w j)=∑ k,R j k*ξ (endUnitAxis k) := by
    have h := congrArg ξ (sum_smul_endUnitAxis (w j))
    simpa only [w,R,WithLp.ofLp_toLp,map_sum,map_smul,smul_eq_mul] using h.symm
  ext i
  let ev : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  change K ((0:SpaceModel),ξ) i=ev (∑ j,ξ (w j) • w j)
  rw [c30rTod5_the_same_native_stationary_flux_reads_its_exact_physical_positive_symbol_in_every_spatial_slope_direction
    G read q p neg sym P K KD ξ i]
  change (∑ k,S i k*ξ (endUnitAxis k))=ev (∑ j,ξ (w j) • w j)
  simp only [map_sum,map_smul,smul_eq_mul,vals]
  calc
    _=∑ k,∑ j,(R j i*R j k)*ξ (endUnitAxis k) := by simp_rw [ge,Finset.sum_mul]
    _=∑ j,∑ k,(R j k*ξ (endUnitAxis k))*R j i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _=∑ j,(∑ k,R j k*ξ (endUnitAxis k))*ev (w j) := by
      simp only [ev,w,R,Finset.sum_mul] <;> rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_native_positive_principal_matrix_factors_the_exact_original_stationary_slope_linear_map
