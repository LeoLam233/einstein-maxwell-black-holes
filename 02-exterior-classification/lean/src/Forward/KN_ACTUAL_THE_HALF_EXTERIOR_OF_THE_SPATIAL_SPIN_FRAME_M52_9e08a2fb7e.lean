import TOD2_FORWARD_KN_ACTUAL_THE_CHOSEN_POSITIVE_SPATIAL_SPIN_FRAME_TURNS_THE_SOURCE_HODGE_FLUX_INTO_THE_SAME_FIBER_ELECTRIC_ROTATION_MATRIX_M50
import TOD2_FORWARD_KN_ACTUAL_TRUE_KILLING_COVECTOR_PAIRED_WITH_THE_SOLE_ORIGINAL_SECOND_MAXWELL_AND_ITS_ACTUAL_ERNST_POTENTIAL_M45
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_PURE_ELECTRIC_SPATIAL_HODGE_DENSITY_IGNORES_ARBITRARY_ROTATING_ADM_SHIFT_WITHOUT_ZERO_SHIFT_OR_RADIAL_TANGENCY_M40

/-! This is the actual local C30R equation dX-flat=2 b *du.
The true time Killing exterior and the real second Maxwell field
supply it, in the exact physical triad which subsequently measures the
rotating Bochner cost. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
local notation "E" => SpaceTimeModel

theorem kn_actual_three_oriented_cyclic_fluxes_determine_the_whole_original_skew_three_matrix
    (A:SpinRealMatrix) (v:Tangent) (sk:∀i j,A j i= -A i j)
    (cyc:∀i:Ix3,A (horizontalCyclicFirst i) (horizontalCyclicSecond i)=v i):
    A=horizontalCurvatureMatrix v:=by
  have h0:A 1 2=v 0:=cyc 0
  have h1:A 2 0=v 1:=cyc 1
  have h2:A 0 1=v 2:=cyc 2
  have same (i:Ix3):A i i=0:=by linarith only [sk i i]
  have k0:A 2 1= -v 0:=by rw [sk 1 2,h0]
  have k1:A 0 2= -v 1:=by rw [sk 2 0,h1]
  have k2:A 1 0= -v 2:=by rw [sk 0 1,h2]
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact same _ | exact h0 | exact h1 | exact h2 | exact k0 | exact k1 | exact k2

theorem kn_actual_scalar_multiplication_of_the_physical_three_vector_commutes_with_its_rotation_twoform
    (a:ℝ) (e:Tangent):horizontalCurvatureMatrix (a • e)=a • (horizontalCurvatureMatrix e:SpinRealMatrix):=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [horizontalCurvatureMatrix]

theorem kn_actual_the_native_half_shift_exterior_is_the_same_original_magnetic_potential_times_the_actual_positive_fiber_rotation_of_the_electric_covector
    (G:Cov2) (B:E→Two) (t:ℝ) (q:SpaceModel) (h:SpinRealMatrix) (N a b:ℝ) (X e:Tangent)
    (np:0<N) (sh:∀i j,h i j=h j i) (ph:∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v)
    (det:0<h.det):
    let σ:=restTimeWrittenSlice t
    let y:=σ q
    let ξ:=fun z:SpaceModel=>fun i:Ix3=>G (σ z) 0 i.succ
    let C:=writtenKillingTwo G (fun _=>eAxis 0)
    let J:=knActualUnitDetADMShear X
    let U:=actualSpinFrame h
    (∀i:Ix3,DifferentiableAt ℝ (fun z=>G z 0 i.succ) y) →
    (∀i j:Ix4,C y i j=2*(a*(B y i j).re+b*(B y i j).im)) →
    IsWrittenSelfDual G B y →
    G y=J.transpose*actualRecoveryStaticBlock (N^2) h*J →
    readRealTwo B y=actualRecoveryStaticElectricSlots (-N) e →
    U.transpose*actualRecoveryRotationHalfExterior ξ q*U=b • (horizontalCurvatureMatrix (U.transpose *ᵥ e):SpinRealMatrix):=by
  intro σ y ξ C J U dg ck dual metric form
  have cov (z:E) (j:Ix4):writtenKillingOne G (fun _=>eAxis 0) z j=G z 0 j:=chartB_axes _ _ _ _
  have part (i j:Ix3):normCutSpatialPartial (fun z=>ξ z j) q i=chartPartial (fun z=>G z 0 j.succ) y i.succ:=by
    have df:HasFDerivAt (fun z:E=>G z 0 j.succ) (fderiv ℝ (fun z:E=>G z 0 j.succ) y) (σ q):=(dg j).hasFDerivAt
    have k:=df.comp q (rest_time_written_slice_hasFDerivAt t q)
    change fderiv ℝ ((fun z:E=>G z 0 j.succ)∘σ) q (endUnitAxis i)=_
    rw [k.fderiv]
    change fderiv ℝ (fun z=>G z 0 j.succ) y (restSpatialToSpaceTime (endUnitAxis i))=_
    rw [rest_spatial_to_true_axes]
    rfl
  let R:=actualRecoveryRotationHalfExterior ξ q
  have half (i j:Ix3):R i j=(1/2:ℝ)*C y i.succ j.succ:=by
    change (1/2:ℝ)*(_-_)= (1/2:ℝ)*dOne (writtenKillingOne G (fun _=>eAxis 0)) y i.succ j.succ
    simp only [part,Tod4.dOne,cov]
  have skew (i j:Ix3):R j i= -R i j:=by
    unfold R actualRecoveryRotationHalfExterior
    ring
  let w:Tangent:=h⁻¹ *ᵥ e
  have cx (i:Ix3):R (horizontalCyclicFirst i) (horizontalCyclicSecond i)= (b • ((Real.sqrt h.det) • w)) i:=by
    let j:Ix4:=(horizontalCyclicFirst i).succ
    let k:Ix4:=(horizontalCyclicSecond i).succ
    have im:physicalPointDual (G y) (readRealTwo B y) 1 j k=(B y j k).im:=by rw [physicalPointDual_eq_coord,one_mul,dual.1];rfl
    have fq:=kn_actual_the_original_spatial_Hodge_flux_of_the_true_electric_wedge_is_independent_of_every_rotating_shift_component N h X e np det i
    rw [metric,form] at im
    have read:(B y j k).im=Real.sqrt h.det*w i:=im.symm.trans fq
    have re:(B y j k).re=0:=by
      change readRealTwo B y (horizontalCyclicFirst i).succ (horizontalCyclicSecond i).succ=0
      rw [form]
      rfl
    rw [half,ck]
    change (1/2:ℝ)*(2*(a*(B y j k).re+b*(B y j k).im))=b*(Real.sqrt h.det*w i)
    rw [re,read]
    ring
  have mt:=kn_actual_three_oriented_cyclic_fluxes_determine_the_whole_original_skew_three_matrix R _ skew cx
  have mt':R=knActualPhysicalSpinFluxMatrix (b • ((Real.sqrt h.det) • w)):=mt
  have sc (a:ℝ) (v:Tangent):knActualPhysicalSpinFluxMatrix (a • v)=a • knActualPhysicalSpinFluxMatrix v:=kn_actual_scalar_multiplication_of_the_physical_three_vector_commutes_with_its_rotation_twoform a v
  change U.transpose*R*U=b • knActualPhysicalSpinFluxMatrix (U.transpose *ᵥ e)
  rw [mt',sc b _,sc (Real.sqrt h.det) w,Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (fun M:SpinRealMatrix=>b • M) (kn_actual_the_positive_true_spatial_spin_frame_declares_the_source_Hodge_flux_in_its_own_oriented_electric_components h e sh ph).2

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_native_half_shift_exterior_is_the_same_original_magnetic_potential_times_the_actual_positive_fiber_rotation_of_the_electric_covector
