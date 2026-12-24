import C30RSeatEndsTheSameOriginalOrdinaryGaussianSectorPaysEveryPhysicalMatrixAndFaradayTimeJetNeededByTheThreeStationaryPotentialsWithoutAnUnpaidKomarOrMaxwellFlatnessAssumptionR2
import C30RSeatEndsEveryActualCountedOrdinaryHorizonCarriesOneCommonSignedContinuationOfItsThreeOriginalADMPotentialsOnItsWholeAngularBodyAtEveryRealGeneratorTimeWithOneExactPeriodR4
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology ClassificationInput Tod4 WedgeEdge Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "PC" => 𝓘(ℝ,Ω)
local notation "RC" => (ModelWithCorners.prod RModel PC)
local notation "RRC" => (ModelWithCorners.prod RModel RC)

/-- The comparison is taken at the true affine time εt; its blown-up point
is then t, not an asymptotic time. This uses the uniformity in all old v. -/
theorem the_uniform_all_time_near_horizon_value_price_makes_the_same_original_sheet_trace_literally_constant_along_every_generator
 (f:E→ℝ)(W:Set E)(b:Ω)
 (all:∀v:ℝ,v • eAxis 0+b.1 • eAxis 2+b.2 • eAxis 3∈W)
 (price:ActualTrueNearHorizonWordPrice W f):
 ∀v:ℝ,f (v • eAxis 0+b.1 • eAxis 2+b.2 • eAxis 3)=f (b.1 • eAxis 2+b.2 • eAxis 3):=by
 intro v
 let z:=fun t:ℝ=>t • eAxis 0+b.1 • eAxis 2+b.2 • eAxis 3
 obtain ⟨C,hc,est⟩:=price []
 have raw(ε:ℝ)(ep:0<ε)(eu:ε<1):|f (z v)-f (z 0)|≤C*ε:=by
   have bound:=est ε ⟨ep,eu⟩ (z (ε*v)) (all _)
   have tr:actualNHDilation ε (z (ε*v))=z v:=by
     simp [actualNHDilation,gncActualFourQuadrantBoost,z,axisRead,eAxis,ep.ne',inv_mul_cancel_left₀]
   have zr:actualNHReferenceRadialScaleCL 0 (z (ε*v))=z 0:=by
     simp [actualNHReferenceRadialScaleCL,z,axisRead,eAxis]
   change |f (actualNHDilation ε (z (ε*v)))-f (actualNHReferenceRadialScaleCL 0 (z (ε*v)))|≤C*ε at bound
   rwa [tr,zr] at bound
 have eq:f (z v)=f (z 0):=by
   by_contra neq
   let h:=|f (z v)-f (z 0)|
   have hp:0<h:=abs_pos.mpr (sub_ne_zero.mpr neq)
   have den:0<2*(C+1):=by nlinarith
   let ε:=min (1/2:ℝ) (h/(2*(C+1)))
   have ep:0<ε:=lt_min (by norm_num) (div_pos hp den)
   have eu:ε<1:=(min_le_left _ _).trans_lt (by norm_num)
   have bound:h≤C*ε:=raw ε ep eu
   have sm:ε*(2*(C+1))≤h:=(le_div_iff₀ den).mp (min_le_right _ _)
   nlinarith
 simpa only [z,zero_smul,zero_add] using eq

/-- Use only the actual positive exterior and the genuine original stationary
flow. Agreement of two arbitrarily continued signed functions elsewhere is
not required. The continuous radial approach transports their *true* value. -/
theorem the_literal_original_stationarity_of_a_smooth_signed_true_potential_and_its_time_independent_sheet_trace_force_invariance_under_the_original_moving_angle
 {C:Type*}[TopologicalSpace C](P:ℝ→C→C)(g:ℝ×(ℝ×C)→V₃)(d:ℝ)(dp:0<d)
 (co:Continuous g)(stat:∀r∈Ioo (0:ℝ) d,∀v s y,g (r,v+s,P s y)=g (r,v,y))
 (sheet:∀v y,g (0,v,y)=g (0,0,y)):
 ∀s y,g (0,0,P s y)=g (0,0,y):=by
 intro s y
 have p:(0:ℝ)∈closure (Ioo (0:ℝ) d):=by rw [closure_Ioo dp.ne];exact ⟨le_rfl,dp.le⟩
 have eq:EqOn (fun r:ℝ=>g (r,s,P s y)) (fun r:ℝ=>g (r,0,y)) (Ioo (0:ℝ) d):=by
   intro r hr
   simpa only [zero_add] using stat r hr 0 s y
 have a:Continuous (fun r:ℝ=>g (r,s,P s y)):=co.comp (continuous_id.prodMk continuous_const)
 have b:Continuous (fun r:ℝ=>g (r,0,y)):=co.comp (continuous_id.prodMk continuous_const)
 exact (sheet s (P s y)).symm.trans (eq.closure a b p)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_uniform_all_time_near_horizon_value_price_makes_the_same_original_sheet_trace_literally_constant_along_every_generator
#print axioms EMClassification.C30RSeatEnds.the_literal_original_stationarity_of_a_smooth_signed_true_potential_and_its_time_independent_sheet_trace_force_invariance_under_the_original_moving_angle
