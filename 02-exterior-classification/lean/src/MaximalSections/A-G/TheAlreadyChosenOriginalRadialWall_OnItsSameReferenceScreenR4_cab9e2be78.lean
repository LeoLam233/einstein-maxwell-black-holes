import C30RTod5TheOriginalTwoRatioRindlerScreenPaysTheExactLogRadialClockSquareBeforeChoosingAnyAngularBufferR2
import C30RTod5TheOneTrueNativeShrinkMetricFamilyPaysTheEntireUniformWeightedAngleReserveFromItsPositiveReferenceClockAtTheActualZeroScaleR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Metric ContinuousLinearMap Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
local notation "Ang" => (ℝ×ℝ)
local notation "Bilin" => (Ang→L[ℝ]Ang→L[ℝ]ℝ)

/-- After the true radial comparison wall fixes its whole log-ratio
interval, the unused angular increments have a second common slope
aperture. The reference cone does not depend on the range of the
two angular increments. It is therefore legitimate to choose that
range only now, and to shrink the true physical coordinates last. -/
theorem c30rTod5_the_actual_fixed_radial_aperture_leaves_a_common_angular_wall_aperture_before_any_angular_width_or_physical_scale
    {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (K V:Set X)(kc:IsCompact K)(vo:IsOpen V)(hv:K⊆V)(α:X→ℝ)(γ:X→Bilin)
    (κ lo hi:ℝ)(kp:0<κ)(lp:0<lo)
    (ap:∀x∈K,0<α x)(sy:∀x∈K,∀u v:Ang,γ x u v=γ x v u)
    (po:∀x∈K,∀u:Ang,u≠0→0<γ x u u)
    (A:ContDiffOn ℝ ∞ α V)
    (B:∀u v:Ang,ContDiffOn ℝ ∞ (fun x=>γ x u v) V):
    ∃d>0,∀x∈K,∀r∈Icc lo hi,∀a:ℝ,|a|≤(2*κ)⁻¹→
      ∀b c:ℝ,|b|≤d→|c|≤d→
      let M:=actualUnequalRindlerStaticFourGram (α x) 1 1 κ r (γ x)
      let p:Ix4→ℝ:=![1,a/r,b,c]
      M.det<0 ∧ 0< -dotProduct p (M⁻¹ *ᵥ p):=by
  let Z:=((ℝ×X)×ℝ)×Ang
  let r:Z→ℝ:=fun q=>q.1.1.1
  let x:Z→X:=fun q=>q.1.1.2
  let a:Z→ℝ:=fun q=>q.1.2
  let G:Z→Mat:=fun q=>actualUnequalRindlerStaticFourGram (α (x q)) 1 1 κ (r q) (γ (x q))
  have rx:ContDiff ℝ ∞ r:=by dsimp only [r,Z];fun_prop
  have xx:ContDiff ℝ ∞ x:=by dsimp only [x,Z];fun_prop
  have ax:ContDiff ℝ ∞ a:=by dsimp only [a,Z];fun_prop
  let V₀:=x ⁻¹' V
  have V₀o:IsOpen V₀:=vo.preimage xx.continuous
  have az:ContDiffOn ℝ ∞ (α∘x) V₀:=A.comp xx.contDiffOn (fun _ hq=>hq)
  have Gs(i j:Ix4):ContDiffOn ℝ ∞ (fun q:Z=>G q i j) V₀:=by
    fin_cases i <;> fin_cases j <;>
      first | exact contDiffOn_const
            | exact (az.mul (contDiffOn_const (c:=(1:ℝ)))).mul contDiffOn_const
            | exact (((((az.mul (contDiffOn_const (c:=(1:ℝ)))).mul (contDiffOn_const (c:=(1:ℝ)))).mul
                (contDiffOn_const (c:=κ^2))).mul ((rx.pow 2).contDiffOn))).neg
            | exact (B (1,0) (1,0)).comp xx.contDiffOn (fun _ hq=>hq)
            | exact (B (1,0) (0,1)).comp xx.contDiffOn (fun _ hq=>hq)
            | exact (B (0,1) (1,0)).comp xx.contDiffOn (fun _ hq=>hq)
            | exact (B (0,1) (0,1)).comp xx.contDiffOn (fun _ hq=>hq)
  let U₀:=V₀∩r ⁻¹' Ioi (0:ℝ)
  have U₀o:IsOpen U₀:=V₀o.inter (isOpen_Ioi.preimage rx.continuous)
  let U:=U₀∩(fun q=>(G q).det) ⁻¹' Iio (0:ℝ)
  have uo:IsOpen U:=
    ((actualMatrix_det_contDiffOn V₀ G Gs).continuousOn.mono inter_subset_left).isOpen_inter_preimage U₀o isOpen_Iio
  let cov:Z→Ix4→ℝ:=fun q=>![1,a q/r q,q.2.1,q.2.2]
  have Cq(i:Ix4):ContinuousOn (fun q:Z=>cov q i) U:=by
    fin_cases i
    · exact continuousOn_const
    · exact ax.continuous.continuousOn.div rx.continuous.continuousOn (fun q hq=>hq.1.2.ne')
    · exact (continuous_fst.comp continuous_snd).continuousOn
    · exact (continuous_snd.comp continuous_snd).continuousOn
  have IC(i j:Ix4):ContinuousOn (fun q:Z=>(G q)⁻¹ i j) U:=
    (actualMatrix_inverse_coefficient_contDiffOn U G (fun i j=>(Gs i j).mono (fun _ hq=>hq.1.1)) (fun q hq=>hq.2.ne) i j).continuousOn
  let sq:Z→ℝ:=fun q=> -dotProduct (cov q) ((G q)⁻¹ *ᵥ cov q)
  have Q:ContinuousOn sq U:=by
    simp only [sq,dotProduct,Matrix.mulVec]
    exact (continuousOn_finsetSum _ (fun i _=>(Cq i).mul
      (continuousOn_finsetSum _ (fun j _=>(IC i j).mul (Cq j))))).neg
  let O:=U∩sq ⁻¹' Ioi (0:ℝ)
  have Oo:IsOpen O:=Q.isOpen_inter_preimage uo isOpen_Ioi
  let c₀:=(2*κ)⁻¹
  let K₀:=((Icc lo hi×ˢK)×ˢIcc (-c₀) c₀)×ˢ({(0:Ang)}:Set Ang)
  have Kc:IsCompact K₀:=((isCompact_Icc.prod kc).prod isCompact_Icc).prod isCompact_singleton
  have KO:K₀⊆O:=by
    rintro ⟨⟨⟨r',y⟩,a'⟩,v⟩ ⟨⟨⟨rr,yy⟩,aa⟩,vv⟩
    have Rp:0<r':=lp.trans_le rr.1
    have V:v=0:=vv
    subst v
    have h:=c30rTod5_the_same_true_rindler_normal_plane_pays_the_exact_radial_comparison_clock_before_any_choice_of_angular_aperture
      (γ y) (sy y yy) (po y yy) (α y) 1 1 κ r' a' (ap y yy) zero_lt_one zero_lt_one kp Rp
    exact ⟨⟨⟨hv yy,Rp⟩,h.1⟩,h.2.2 (abs_le.mpr aa)⟩
  obtain ⟨d,dp,nn⟩:=Kc.exists_cthickening_subset_open Oo KO
  refine ⟨d,dp,?_⟩
  intro y yy r' rr a' aa b c bb cc M p
  have bc:‖((b,c):Ang)‖≤d:=by
    simpa only [Prod.norm_def,Real.norm_eq_abs] using (max_le bb cc)
  have e:(((r',y),a'),(b,c))∈O:=nn (mem_cthickening_of_dist_le _ (((r',y),a'),(0:Ang)) d K₀
    ⟨⟨⟨rr,yy⟩,abs_le.mp aa⟩,rfl⟩ (by simpa only [Prod.dist_eq,dist_self,dist_zero_right,max_le_iff] using ⟨dp.le,bc⟩))
  exact ⟨e.1.2,e.2⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_actual_fixed_radial_aperture_leaves_a_common_angular_wall_aperture_before_any_angular_width_or_physical_scale
