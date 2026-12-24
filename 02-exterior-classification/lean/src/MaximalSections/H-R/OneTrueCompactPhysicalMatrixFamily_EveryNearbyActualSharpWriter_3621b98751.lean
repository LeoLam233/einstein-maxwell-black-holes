import C30RTod5OneActualCompactLogRatioRoomGivesEveryNearbyOriginalHarmonicMetricAUniformStrictClockAndWeightReserveR4

namespace EMClassification.Tod4
open Set Filter Function Topology Metric Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "Mat" => Matrix Ix4 Ix4 ℝ

/-- A compact banking of genuine reference matrices pays strictly
negative determinant and inverse-time margins for every close
actual matrix, before choosing scales, parameters or graph. -/
theorem c30rTod5_every_nearby_true_matrix_of_a_single_compact_physical_family_keeps_one_det_and_inverse_time_reserve
    (K:Set Mat)(Kc:IsCompact K)
    (price:∀M∈K,M.det<0 ∧ (M⁻¹) 0 0<0):
    ∃δ>0,∃ν>0,∃l>0,∀M∈K,∀B:Mat,dist B M≤δ→B.det≤ -ν ∧ (B⁻¹) 0 0≤ -l:=by
  by_cases K₀:K.Nonempty
  · let Δ:=fun x:Mat=>x.det
    let dt:=fun x:Mat=>(x⁻¹) 0 0
    have slots(i j:Ix4):ContDiff ℝ ∞ (fun x:Mat=>x i j):=
      contDiff_pi.mp (contDiff_pi.mp (contDiff_id : ContDiff ℝ ∞ (id:Mat→Mat)) i) j
    have dc:Continuous Δ:=continuousOn_univ.mp
      (actualMatrix_det_contDiffOn (univ:Set Mat) id (fun i j=>(slots i j).contDiffOn)).continuousOn
    let V:=Δ⁻¹' Iio (0:ℝ)
    have Vo:IsOpen V:=isOpen_Iio.preimage dc
    have vd(x:Mat)(hx:x∈V):x.det≠0:=(show x.det<0 from hx).ne
    have tc:ContinuousOn dt V:=(actualMatrix_inverse_coefficient_contDiffOn V id
      (fun i j=>(slots i j).contDiffOn) vd 0 0).continuousOn
    have KV:K⊆V:=fun x hx=>(price x hx).1
    obtain ⟨a,aK,amax⟩:=Kc.exists_isMaxOn K₀ dc.continuousOn
    obtain ⟨b,bK,bmax⟩:=Kc.exists_isMaxOn K₀ (tc.mono KV)
    let ν:= -(Δ a)/2
    let l:= -(dt b)/2
    have νp:0<ν:=half_pos (neg_pos.mpr (price a aK).1)
    have lp:0<l:=half_pos (neg_pos.mpr (price b bK).2)
    let O:=(V∩Δ⁻¹' Iio (-ν))∩dt⁻¹' Iio (-l)
    have Oo:IsOpen O:=(tc.mono inter_subset_left).isOpen_inter_preimage
      (Vo.inter (isOpen_Iio.preimage dc)) isOpen_Iio
    have KO:K⊆O:=by
      intro x hx
      have da:Δ x≤Δ a:=amax hx
      have db:dt x≤dt b:=bmax hx
      exact ⟨⟨KV hx,da.trans_lt (by dsimp only [ν];linarith only [(price a aK).1])⟩,
        db.trans_lt (by dsimp only [l];linarith only [(price b bK).2])⟩
    obtain ⟨δ,δp,inc⟩:=Kc.exists_cthickening_subset_open Oo KO
    refine ⟨δ,δp,ν,νp,l,lp,?_⟩
    intro M hM B near
    have inO:B∈O:=inc (mem_cthickening_of_dist_le B M δ K hM near)
    exact ⟨le_of_lt inO.1.2,le_of_lt inO.2⟩
  · refine ⟨1,one_pos,1,one_pos,1,one_pos,?_⟩
    intro M hm
    exact (K₀ ⟨M,hm⟩).elim

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_nearby_true_matrix_of_a_single_compact_physical_family_keeps_one_det_and_inverse_time_reserve
