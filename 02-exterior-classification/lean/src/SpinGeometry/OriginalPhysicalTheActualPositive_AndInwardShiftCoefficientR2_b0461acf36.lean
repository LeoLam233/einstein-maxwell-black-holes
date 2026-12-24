import C30RSeatSpin.OriginalPhysicalTheSameFiniteReflectingRoomSuppliesItsNativeInwardSeedAndItsZeroOriginalSeamFluxR3
import TOD4_GRAPH_FACE_ACTUAL_NULL_WEDGE_SMOOTH_FROM_RETURN_R7

/-! The measured positive intrinsic angular plane itself identifies the
even part of every ambient vector. The mixed zero on the original four
forms is therefore precisely the mixed zero needed by the true seam
flux, before choosing any original Hodge or Killing matrix representation. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 SpinClifford SpinEnd
open scoped ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Rr" => actualFaceReflectLinear
local notation "Sg" => actualGraphFaceMetricSign

theorem c30rTod2_the_actual_even_angular_plane_and_its_positive_rank_metric_give_all_four_original_seam_mixed_zeros_and_the_true_shift_coefficient
    (B:ChartBilinear)(T:E)(D:ℝ)(Dp:0<D)(qp:0<1+B T T)
    (J:V→L[ℝ]E)(ell:V→L[ℝ]ℝ)(c:ℝ)(cp:0<c)(cut:∀w:V,ell w=c*w 0)
    (plane:∀z:E,(∃w:V,w 0=0 ∧ J w=z)↔Rr z=z)
    (turn:∀n v,B (Rr n) (Rr v)=B n v)(even:Rr T=T)
    (F:Ix4→ChartBilinear)
    (raw:∀n v:E,n 2=0→n 3=0→v 0=0→v 1=0→∀i:Ix4,F i n v=0):
    let q:=1+B T T
    let R:=actualNativeFiniteFaceRankMetric B T D 1
    let S:=ell.ker.map J.toLinearMap
    (∀v:V,v≠0→0<R (J v) (J v)) →
    (∃v:V,T=J v ∧ ell v=0) ∧
    (∀i:Ix3,B T (J (endUnitAxis i))/q=(q/D)*R T (J (endUnitAxis i))) ∧
    ∀i n v,(∀u∈S,B n u=0)→v∈S→F i n v=0:=by
  intro q R S positive
  have plate(z:E):z∈S↔Rr z=z:=by
    constructor
    · intro h
      obtain ⟨w,wl,eq⟩:=Submodule.mem_map.mp h
      have ww:ell w=0:=wl
      rw [cut] at ww
      exact (plane z).mp ⟨w,(mul_eq_zero.mp ww).resolve_left cp.ne',eq⟩
    · intro hz
      obtain ⟨w,hz,eq⟩:=(plane z).mpr hz
      exact Submodule.mem_map.mpr ⟨w,by change ell w=0;rw [cut,hz,mul_zero],eq⟩
  obtain ⟨v₀,hv₀,vt⟩:=(plane T).mpr even
  have vt0:ell v₀=0:=by rw [cut,hv₀,mul_zero]
  have pB(z:E)(hz:Rr z=z)(ne:z≠0):0<B z z:=by
    obtain ⟨v,_,eq⟩:=(plane z).mpr hz
    have vn:v≠0:=by
      intro h
      exact ne (eq.symm.trans (h ▸ map_zero J))
    have e:=positive v vn
    rw [eq] at e
    change 0<D*(B z z-(1*(2+1*B T T)/(1+1*B T T)^2)*(B T z*B T z)) at e
    have cc:0≤1*(2+1*B T T)/(1+1*B T T)^2:=by
      apply div_nonneg _ (sq_nonneg _)
      linarith only [qp]
    exact (mul_nonneg cc (mul_self_nonneg _)).trans_lt (sub_pos.mp ((mul_pos_iff_of_pos_left Dp).mp e))
  have refl(z:E):Rr (Rr z)=z:=by
    apply PiLp.ext
    intro j
    rw [actualFaceReflectLinear_slot,actualFaceReflectLinear_slot,←mul_assoc,actualGraphFaceMetricSign_sq,one_mul]
  refine ⟨⟨v₀,vt.symm,vt0⟩,?_,?_⟩
  · intro i
    have qt:1+1*B T T≠0:=by simpa only [one_mul] using qp.ne'
    have p:=actual_native_the_same_clock_free_rank_metric_pairs_the_actual_Killing_column_with_the_original_covector
      B T (J (endUnitAxis i)) D 1 qt
    change B T (J (endUnitAxis i))/q=(q/D)*actualNativeFiniteFaceRankMetric B T D 1 T (J (endUnitAxis i))
    rw [p,one_mul]
    change B T (J (endUnitAxis i))/q=(q/D)*(D/q^2*B T (J (endUnitAxis i)))
    field_simp [show q≠0 from qp.ne',Dp.ne']
  · intro i n v hn hv
    have vfix: Rr v=v:=(plate v).mp hv
    let w: E:=(1/2:ℝ) • (n+Rr n)
    have wfix:Rr w=w:=by
      simp only [w,map_smul,map_add,refl]
      rw [add_comm (Rr n) n]
    have nw:B n w=0:=hn w ((plate w).mpr wfix)
    have nt:B (Rr n) w=0:=by
      have r:=turn n w
      rw [wfix,nw] at r
      exact r
    have wz:B w w=0:=by
      change B ((1/2:ℝ) • (n+Rr n)) w=0
      simp only [map_smul,_root_.smul_apply,smul_eq_mul,map_add,_root_.add_apply,nw,nt,add_zero,mul_zero]
    have wzero:w=0:=by
      by_contra h
      exact (ne_of_gt (pB w wfix h)) wz
    have n₂:n 2=0:=by
      have a:=congrArg (fun x:E=>x 2) wzero
      change (1/2:ℝ)*(n 2+Rr n 2)=0 at a
      rw [actualFaceReflectLinear_slot,show Sg 2=(1:ℝ) by rfl,one_mul] at a
      linarith only [a]
    have n₃:n 3=0:=by
      have a:=congrArg (fun x:E=>x 3) wzero
      change (1/2:ℝ)*(n 3+Rr n 3)=0 at a
      rw [actualFaceReflectLinear_slot,show Sg 3=(1:ℝ) by rfl,one_mul] at a
      linarith only [a]
    have a:=congrArg (fun x:E=>x 0) vfix
    have b:=congrArg (fun x:E=>x 1) vfix
    change Rr v 0=v 0 at a
    change Rr v 1=v 1 at b
    rw [actualFaceReflectLinear_slot,show Sg 0=(-1:ℝ) by rfl,neg_one_mul] at a
    rw [actualFaceReflectLinear_slot,show Sg 1=(-1:ℝ) by rfl,neg_one_mul] at b
    exact raw n v n₂ n₃ (by linarith only [a]) (by linarith only [b]) i

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_actual_even_angular_plane_and_its_positive_rank_metric_give_all_four_original_seam_mixed_zeros_and_the_true_shift_coefficient
