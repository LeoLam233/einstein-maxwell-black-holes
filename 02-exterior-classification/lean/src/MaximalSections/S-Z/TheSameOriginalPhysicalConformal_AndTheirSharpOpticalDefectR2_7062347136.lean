import C30RTod5TheSameOriginalHarmonicRadiusAndEachTrueScalarColumnGiveTheirExactGradedOneDerivativePricesR5
import C30RTod5TheSameActualConformalGraphMetricGivesPureFullOrderWordsForItsLiteralSpinFrameAndCoframeR3
import integration_tod3.SpinActualNativeConformalFrame
import integration_tod3.SpinActualNativeArbitraryWeightedCurrent

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
local notation "E" => SpaceModel
local notation "SS" => C30RTod5TrueWeightedScalar
local notation "SV" => C30RTod5TrueWeightedVector
local notation "∂" => normCutSpatialPartial

def c30rTod5TrueConformalNativeCovector (h:SpatialCov2)(L:E→ℝ)(f:E→ℝ)(x:E):V3:=
  (actualSpinFrame (nativeSpinConformalMetric h L x)).transpose *ᵥ (fun i=>∂ f x i)

theorem c30rTod5_the_same_physical_conformal_frame_reads_the_original_harmonic_differential_before_and_after_both_positive_lapses
    (h:SpatialCov2)(L:E→ℝ)(x:E)(lp:0<L x)
    (sy:∀i j,h x i j=h x j i)(po:∀v:V3,v≠0→0<spinPhysicalQuadratic (h x) v):
    ∀f:E→ℝ,actualNativeFrameD h f x=L x • c30rTod5TrueConformalNativeCovector h L f x:=by
  let G:=nativeSpinConformalMetric h L x
  have h0:actualSpinFrame G=(L x)⁻¹ • actualSpinFrame (h x):=
    actual_native_spin_dual_frame_conformal (h x) (L x) lp sy po
  have e:actualSpinFrame (h x)=L x • actualSpinFrame G:=by
    rw [h0,smul_smul,mul_inv_cancel₀ lp.ne',one_smul]
  intro f
  change (actualSpinFrame (h x)).transpose *ᵥ (fun i=>∂ f x i)=
    L x • ((actualSpinFrame G).transpose *ᵥ (fun i=>∂ f x i))
  rw [e,Matrix.transpose_smul,Matrix.smul_mulVec]

theorem c30rTod5_the_same_original_physical_logarithmic_gradient_is_the_conformal_reading_of_its_own_positive_optical_lapse
    (h:SpatialCov2)(L:E→ℝ)(x:E)(lp:0<L x)
    (sy:∀i j,h x i j=h x j i)(po:∀v:V3,v≠0→0<spinPhysicalQuadratic (h x) v)
    (ld:DifferentiableAt ℝ L x):
    actualNativeFrameD h (fun y=>Real.log (L y)) x=c30rTod5TrueConformalNativeCovector h L L x:=by
  have D:HasFDerivAt (fun y=>Real.log (L y)) ((L x)⁻¹ • fderiv ℝ L x) x:=
    (Real.hasDerivAt_log lp.ne').comp_hasFDerivAt x ld.hasFDerivAt
  have row:(fun i=>∂ (fun y=>Real.log (L y)) x i)=(L x)⁻¹ • (fun i=>∂ L x i):=by
    funext i
    exact congrArg (fun A:E→L[ℝ]ℝ=>A (endUnitAxis i)) D.fderiv
  rw [c30rTod5_the_same_physical_conformal_frame_reads_the_original_harmonic_differential_before_and_after_both_positive_lapses h L x lp sy po]
  unfold c30rTod5TrueConformalNativeCovector
  rw [row,Matrix.mulVec_smul,smul_smul,mul_inv_cancel₀ lp.ne',one_smul]

theorem c30rTod5_the_original_four_normalized_Maxwell_differentials_and_the_same_logarithmic_gradient_have_all_their_native_weights
    (h:SpatialCov2)(L f b p j w:E→ℝ)(R M pc jc:ℝ)(R1:1≤R)
    (fR:SS R 1 1 (fun x=>f x/‖x‖-M))
    (b0:SS R 0 1 b)(p1:SS R 1 1 (fun x=>p x-pc))(j1:SS R 1 1 (fun x=>j x-jc))
    (W0:SS R 0 0 w)(W2:SS R 2 2 (fun x=>w x-1))
    (D:SS R 1 2 (fun x=>L x-f x))
    (ls:ContDiffOn ℝ ∞ L (restActualExteriorOpen R))
    (legal:∀x:E,R<‖x‖→0<L x ∧ (∀i j,h x i j=h x j i) ∧
      ∀v:V3,v≠0→0<spinPhysicalQuadratic (h x) v)
    (frame:∀i j,SS R 0 0 (fun x=>actualSpinFrame (nativeSpinConformalMetric h L x) i j)):
    let P:=fun x=>w x • c30rTod5TrueConformalNativeCovector h L f x
    let Q:=fun x=>(-w x) • c30rTod5TrueConformalNativeCovector h L b x
    let P₁:=fun x=>(-w x) • c30rTod5TrueConformalNativeCovector h L p x
    let Q₁:=fun x=>(-w x) • c30rTod5TrueConformalNativeCovector h L j x
    let g:=fun x=>actualNativeFrameD h (fun y=>Real.log (L y)) x
    SV R 0 0 P ∧ SV R 1 1 Q ∧ SV R 2 2 P₁ ∧ SV R 2 2 Q₁ ∧
      SV R 2 2 (fun x=>P x-g x) ∧ SV R 0 0 g:=by
  intro P Q P₁ Q₁ g
  let O:=restActualExteriorOpen R
  let J:=fun x=>(actualSpinFrame (nativeSpinConformalMetric h L x)).transpose
  let d:=fun (u:E→ℝ) x i=>∂ u x i
  let v:=fun u=>c30rTod5TrueConformalNativeCovector h L u
  have F(i j:Ix3):SS R 0 0 (fun x=>J x i j):=frame j i
  have pull {k n:ℕ}(u:E→ℝ)(h:SV R k n (d u)):SV R k n (v u):=by
    change SV R k n (fun x=>J x *ᵥ d u x)
    simpa only [zero_add] using
      c30rTod5_the_same_true_three_by_three_frame_multiplies_all_graded_original_vector_slots J (d u) F h
  have f0:SV R 0 0 (d f):=
    c30rTod5_the_same_linearly_growing_potential_with_a_graded_radial_ratio_has_its_true_pure_bounded_differential f M R R1 fR
  have db:SV R 1 1 (d b):=b0.derivative
  have dp:SV R 2 1 (d p):=fun i=>
    c30rTod5_differentiating_the_same_raw_harmonic_scalar_discards_only_its_own_constant_and_no_weight p pc p1 i
  have dj:SV R 2 1 (d j):=fun i=>
    c30rTod5_differentiating_the_same_raw_harmonic_scalar_discards_only_its_own_constant_and_no_weight j jc j1 i
  have dD:SV R 2 2 (d (fun x=>L x-f x)):=D.derivative
  have now:SS R 0 0 (fun x=> -w x):=by simpa only [neg_one_mul] using W0.scale (-1)
  have fs:ContDiffOn ℝ ∞ f O:=(ls.sub D.1).congr (fun x _=>by ring)
  have delta(x:E)(hx:x∈O):d (fun z=>L z-f z) x=d L x-d f x:=by
    have nn:O∈𝓝 x:=(rest_actual_exterior_isOpen R).mem_nhds hx
    have a:=((ls.contDiffAt nn).differentiableAt (by simp)).hasFDerivAt
    have b:=((fs.contDiffAt nn).differentiableAt (by simp)).hasFDerivAt
    funext i
    exact congrArg (fun A:E→L[ℝ]ℝ=>A (endUnitAxis i)) (a.sub b).fderiv
  have gE(x:E)(hx:x∈O):g x=v L x:=by
    obtain ⟨lp,sy,po⟩:=legal x hx
    exact c30rTod5_the_same_original_physical_logarithmic_gradient_is_the_conformal_reading_of_its_own_positive_optical_lapse
      h L x lp sy po ((ls.contDiffAt ((rest_actual_exterior_isOpen R).mem_nhds hx)).differentiableAt (by simp))
  have dd:SV R 0 0 (d L):=by
    intro i
    refine (((dD i).trade.trade).add (f0 i)).congr (fun x hx=>?_ )
    have h:=congrArg (fun V:V3=>V i) (delta x hx)
    change d (fun z=>L z-f z) x i=d L x i-d f x i at h
    change d (fun z=>L z-f z) x i+d f x i=d L x i
    rw [h,sub_add_cancel]
  have g0:SV R 0 0 g:=fun i=>(pull L dd i).congr
    (fun x hx=>congrArg (fun W:V3=>W i) (gE x hx).symm)
  have Wd:=C30RTod5TrueWeightedVector.smul W2 (pull f f0)
  have raw:=Wd.sub (pull (fun x=>L x-f x) dD)
  refine ⟨C30RTod5TrueWeightedVector.smul W0 (pull f f0),
    C30RTod5TrueWeightedVector.smul now (pull b db),
    C30RTod5TrueWeightedVector.smul now (pull p (fun i=>(dp i).weaken (by decide : 2≤2) (by decide : 1≤2))),
    C30RTod5TrueWeightedVector.smul now (pull j (fun i=>(dj i).weaken (by decide : 2≤2) (by decide : 1≤2))),
    fun i=>?_ ,g0⟩
  refine (raw i).congr (fun x hx=>?_ )
  change ((w x-1) • v f x-v (fun z=>L z-f z) x) i=(w x • v f x-g x) i
  rw [gE x hx]
  change ((w x-1) • (J x *ᵥ d f x)-J x *ᵥ d (fun z=>L z-f z) x) i=
    (w x • (J x *ᵥ d f x)-J x *ᵥ d L x) i
  rw [delta x hx]
  simp only [Matrix.mulVec_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

#print axioms c30rTod5_the_same_physical_conformal_frame_reads_the_original_harmonic_differential_before_and_after_both_positive_lapses
#print axioms c30rTod5_the_same_original_physical_logarithmic_gradient_is_the_conformal_reading_of_its_own_positive_optical_lapse
#print axioms c30rTod5_the_original_four_normalized_Maxwell_differentials_and_the_same_logarithmic_gradient_have_all_their_native_weights
end
end EMClassification.Tod4
