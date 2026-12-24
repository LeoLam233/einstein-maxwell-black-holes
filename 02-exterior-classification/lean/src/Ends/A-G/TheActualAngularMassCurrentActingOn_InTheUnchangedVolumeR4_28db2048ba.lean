import C30RSeatEndsOneActualCompactAngularDensityFluxHasZeroIntegralInItsOwnOriginalMetricMeasureWithoutAssumingAWrittenOrGlobalStokesIdentityR2
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod4
noncomputable section
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "EC" => 𝓘(ℝ,LabelPlane)
local notation "RC" => 𝓘(ℝ,ℝ)
variable {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C]

theorem a_smooth_physical_angular_test_reads_its_own_derivative_against_the_genuine_vector_in_an_actual_written_density_chart
 (e:OpenPartialHomeomorph C LabelPlane)(x:C)(hx:x∈e.source)
 (ed:MDifferentiableAt PC EC e x)(bd:MDifferentiableAt EC PC e.symm (e x))
 (φ:C→ℝ)(ph:ContMDiff PC RC ∞ φ)
 (X:∀u:C,TangentSpace PC u)(c:ℝ)(α:Fin 2→LabelPlane)(J:Fin 2→ℝ)
 (written:(∑l:Fin 2,J l • α l)=c • (mfderiv PC EC e x) (X x)):
 (∑l:Fin 2,(fderiv ℝ (φ∘e.symm) (e x) (α l))*J l)=c*(show ℝ from mfderiv PC RC φ x (X x)):=by
 let η:=φ∘e.symm
 have dη:MDifferentiableAt EC RC η (e x):=(ph _).mdifferentiableAt (by simp) |>.comp _ bd
 have germ:η∘e=ᶠ[𝓝 x]φ:=by
   filter_upwards [e.open_source.mem_nhds hx] with y hy
   exact congrArg φ (e.left_inv hy)
 have val:=DFunLike.congr_fun (germ.mfderiv_eq (I:=PC) (I':=RC)) (X x)
 rw [mfderiv_comp x dη ed,mfderiv_eq_fderiv] at val
 have eq:fderiv ℝ η (e x) (mfderiv PC EC e x (X x))=(show ℝ from mfderiv PC RC φ x (X x)):=val
 let u:LabelPlane:=mfderiv PC EC e x (X x)
 change (∑l:Fin 2,J l • α l)=c • u at written
 have dil:=congrArg (fderiv ℝ η (e x)) written
 simp only [map_sum,map_smul,smul_eq_mul] at dil
 rw [←eq]
 simpa only [η,u,mul_comm] using dil

/-- Local Stokes with the actual scalar cutoff. Neither the cutoff error
nor the zero integral is prescribed. The current J in the hypothesis is
the uncut true density; it need only be smooth in this writer. -/
theorem the_original_angular_vector_and_its_actual_local_coordinate_divergence_pay_the_full_compact_test_identity_in_their_own_metric_measure
 [MeasurableSpace C][BorelSpace C]
 (A:ActualOriginalAngleMetricAtlas C)(μ:Measure C)
 (read:∀i,μ.restrict (A.chart i).source=(A.localMeasure i).restrict (A.chart i).source)
 (i:C)(φ:C→ℝ)(ph:ContMDiff PC RC ∞ φ)(hk:HasCompactSupport φ)(hs:tsupport φ⊆(A.chart i).source)
 (E:C→ℝ)(X:∀x:C,TangentSpace PC x)
 (hm:Measurable (fun x=>φ x*E x+(show ℝ from mfderiv PC RC φ x (X x))))
 (α:Fin 2→LabelPlane)(J:Fin 2→LabelPlane→ℝ)
 (es:ContMDiffOn PC EC ∞ (A.chart i) (A.chart i).source)
 (bs:ContMDiffOn EC PC ∞ (A.chart i).symm (A.chart i).target)
 (reg:∀l,ContDiffOn ℝ 1 (J l) (A.chart i).target)
 (frame:∀x∈(A.chart i).source,(∑l:Fin 2,J l (A.chart i x) • α l)=
    A.realDensity i (A.chart i x) • (mfderiv PC EC (A.chart i) x) (X x))
 (eq:∀z∈(A.chart i).target,(∑l:Fin 2,fderiv ℝ (J l) z (α l))=A.realDensity i z*E ((A.chart i).symm z)):
 (∫x,φ x*E x+(show ℝ from mfderiv PC RC φ x (X x)) ∂μ)=0:=by
 classical
 let e:=A.chart i
 let η:=φ∘e.symm
 let P(l:Fin 2)(z:LabelPlane):ℝ:=if z∈e.target then η z*J l z else 0
 let K:=e '' tsupport φ
 have kc:IsCompact K:=hk.image_of_continuousOn (e.continuousOn.mono hs)
 have kt:K⊆e.target:=by rintro _ ⟨x,h,rfl⟩;exact e.map_source (hs h)
 have off(z:LabelPlane)(nz:z∉K)(l:Fin 2):P l z=0:=by
   by_cases t:z∈e.target
   · have n:e.symm z∉tsupport φ:=fun H=>nz ⟨e.symm z,H,e.right_inv t⟩
     simp [P,t,η,image_eq_zero_of_notMem_tsupport n]
   · simp [P,t]
 have zeroOutside(l:Fin 2):tsupport (P l)⊆K:=by
   apply closure_minimal _ kc.isClosed
   exact fun z hz=>by by_contra H;exact hz (off z H l)
 have germ(l:Fin 2){z:LabelPlane}(hz:z∈e.target):P l=ᶠ[𝓝 z](fun y=>η y*J l y):=by
   filter_upwards [e.open_target.mem_nhds hz] with y hy
   simp [P,hy]
 have smoothEta{z:LabelPlane}(hz:z∈e.target):ContDiffAt ℝ ∞ η z:=
  contMDiffAt_iff_contDiffAt.mp ((ph (e.symm z)).comp z (bs.contMDiffAt (e.open_target.mem_nhds hz)))
 have sm(l:Fin 2):ContDiff ℝ 1 (P l):=by
   rw [contDiff_iff_contDiffAt]
   intro z
   by_cases h:z∈e.target
   · exact (((smoothEta h).of_le (by simp)).mul ((reg l).contDiffAt (e.open_target.mem_nhds h))).congr_of_eventuallyEq (germ l h)
   · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
     filter_upwards [kc.isClosed.isOpen_compl.mem_nhds (fun H=>h (kt H))] with y hy
     exact off y hy l
 have nh(x:C)(h:x∉e.source):φ x*E x+(show ℝ from mfderiv PC RC φ x (X x))=0:=by
   have n:x∉tsupport φ:=fun H=>h (hs H)
   have f:φ=ᶠ[𝓝 x](fun _=>(0:ℝ)):=notMem_tsupport_iff_eventuallyEq.mp n
   have derivative:=f.mfderiv_eq (I:=PC) (I':=RC)
   rw [mfderiv_const] at derivative
   have vanish:(show ℝ from mfderiv PC RC φ x (X x))=0:=by
     rw [derivative];change (tangentSpaceCast RC 0 (φ x)) (0:ℝ)=0
     exact map_zero _
   rw [vanish,add_zero,image_eq_zero_of_notMem_tsupport n,zero_mul]
 apply the_compact_current_on_an_actual_angular_room_has_zero_integral_in_the_original_volume_from_its_literal_derivatives_and_the_real_metric_density A μ read i _ hm α P sm (fun l=>kc.of_isClosed_subset isClosed_closure (zeroOutside l)) (fun l=>(zeroOutside l).trans kt) nh
 intro z hz
 have deriv(l:Fin 2):fderiv ℝ (P l) z (α l)=η z*fderiv ℝ (J l) z (α l)+J l z*fderiv ℝ η z (α l):=by
   rw [(germ l hz).fderiv_eq,fderiv_fun_mul ((smoothEta hz).differentiableAt (by simp)) (((reg l).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt one_ne_zero)]
   rfl
 have test:=a_smooth_physical_angular_test_reads_its_own_derivative_against_the_genuine_vector_in_an_actual_written_density_chart e (e.symm z) (e.map_target hz) ((es.contMDiffAt (e.open_source.mem_nhds (e.map_target hz))).mdifferentiableAt (by simp)) (by rw [e.right_inv hz];exact (bs.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)) φ ph X (A.realDensity i (e (e.symm z))) α (fun l=>J l (e (e.symm z))) (frame _ (e.map_target hz))
 rw [e.right_inv hz] at test
 rw [Finset.sum_congr rfl (fun l _=>deriv l),Finset.sum_add_distrib,←Finset.mul_sum,eq z hz]
 have cross:(∑l:Fin 2,J l z*fderiv ℝ η z (α l))=A.realDensity i z*(show ℝ from mfderiv PC RC φ (e.symm z) (X (e.symm z))):=by simpa only [η,mul_comm] using test
 rw [cross]
 have scalar(a b c d:ℝ):a*(b*c+d)=b*(a*c)+a*d:=by ring
 exact scalar _ _ _ _

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_angular_vector_and_its_actual_local_coordinate_divergence_pay_the_full_compact_test_identity_in_their_own_metric_measure
