import C30RSeatEndsInEveryTruePositiveRescaledEndRoomTheSameOriginalHodgeMarkAndGenuineStationaryVelocityReadBothLiteralMaxwellCorrectedKomarTensorsOnAllAngularAndNormalColumnsR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod3.Recovery Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


private abbrev TrueFourHodgeInput := Ix4→Ix4→Ix4→ℝ
private def trueSignedFourHodgeAnswer (x:TrueFourHodgeInput)(i j:Ix4):ℝ:=
 let g:FourMatrix:=x 0;let F:FourMatrix:=x 1;let K:FourMatrix:=x 2;let a:=x 3 0 0;let b:=x 3 0 1;let σ:=x 3 0 2
 let J:=physicalPointDual g F σ;let Z:=physicalPointDual g K σ
 |J i j|+|Z i j|+|K i j-2*(a*F i j+b*J i j)|+|Z i j-2*(a*J i j-b*F i j)|

private theorem truePhysicalPointHodgeContinuous {X:Type*}[TopologicalSpace X]
 (g f:X→FourMatrix)(s:X→ℝ)(x:X)(ng:(g x).det≠0)
 (gc:ContinuousAt g x)(fc:ContinuousAt f x)(sc:ContinuousAt s x)(i j:Ix4):
 ContinuousAt (fun q=>physicalPointDual (g q) (f q) (s q) i j) x:=by
 have ic:ContinuousAt (fun q=>(g q)⁻¹) x:=by
   apply ContinuousAt.comp (g:=fun A:FourMatrix=>A⁻¹) _ gc
   apply continuousAt_matrix_inv
   have fn : (Ring.inverse : ℝ→ℝ)=fun t=>t⁻¹ := by
     funext t
     exact Ring.inverse_eq_inv t
   rw [fn]
   exact (continuousAt_inv₀ ng : ContinuousAt (Inv.inv : ℝ→ℝ) (g x).det)
 have tc:ContinuousAt (fun q=>((g q)⁻¹).transpose) x:=by
   apply continuousAt_pi.mpr;intro a;apply continuousAt_pi.mpr;intro b
   exact (continuous_apply a).continuousAt.comp ((continuous_apply b).continuousAt.comp ic)
 have mc:ContinuousAt (fun q=>((g q)⁻¹*f q)*((g q)⁻¹).transpose) x:=(ic.mul fc).mul tc
 have dc:ContinuousAt (fun q=>(g q).det) x:=continuous_id.matrix_det.continuousAt.comp gc
 unfold physicalPointDual signedHodgeMatrix
 refine ((sc.mul (Real.continuous_sqrt.continuousAt.comp dc.neg)).div_const 2).mul ?_
 apply tendsto_finsetSum;intro a _
 apply tendsto_finsetSum;intro b _
 exact continuousAt_const.mul ((continuous_apply b).continuousAt.comp ((continuous_apply a).continuousAt.comp mc))

/-- The denominator is just that of the true nondegenerate four-metric.
The orientation is allowed to differ between genuine receiving rooms. -/
theorem uniform_material_four_metric_and_Komar_entries_with_a_genuine_negative_determinant_margin_bound_both_true_Maxwell_corrected_Killing_reads_for_either_orientation
 (B ν:ℝ)(B₁:1≤B)(ν₀:0<ν):
 ∃C≥0,∀(g F K:FourMatrix)(a b σ:ℝ),(σ=1 ∨ σ= -1)→
   (∀i j:Ix4,|g i j|≤B ∧ |F i j|≤B ∧ |K i j|≤B)→|a|≤B→|b|≤B→g.det≤ -ν→
   ∀i j:Ix4,
   let J:=physicalPointDual g F σ i j;let Z:=physicalPointDual g K σ i j
   |J|≤C ∧ |Z|≤C ∧ |K i j-2*(a*F i j+b*J)|≤C ∧ |Z-2*(a*J-b*F i j)|≤C:=by
 classical
 let cube:Set TrueFourHodgeInput:=Set.Icc (fun _ _ _=> -B) (fun _ _ _=>B)
 let S:=cube ∩ {z:TrueFourHodgeInput|(show FourMatrix from z 0).det≤ -ν}
 have sd:Continuous (fun z:TrueFourHodgeInput=>(show FourMatrix from z 0).det):=(show Continuous (fun z:TrueFourHodgeInput=>(show FourMatrix from z 0)) from continuous_apply 0).matrix_det
 have sc:IsCompact S:=isCompact_Icc.inter_right (isClosed_le sd continuous_const)
 have hc(i j:Ix4):ContinuousOn (fun z=>trueSignedFourHodgeAnswer z i j) S:=by
   intro z hz
   have d:(show FourMatrix from z 0).det≠0:=((show (show FourMatrix from z 0).det≤ -ν from hz.2).trans_lt (neg_lt_zero.mpr ν₀)).ne
   have op(k m n:Ix4):ContinuousAt (fun z:TrueFourHodgeInput=>z k m n) z:=
     (continuous_apply n).continuousAt.comp ((continuous_apply m).continuousAt.comp (continuous_apply k).continuousAt)
   have dr(k:Ix4):ContinuousAt (fun z:TrueFourHodgeInput=>physicalPointDual (z 0) (z k) (z 3 0 2) i j) z:=
     truePhysicalPointHodgeContinuous (fun q:TrueFourHodgeInput=>q 0) (fun q:TrueFourHodgeInput=>q k) (fun q:TrueFourHodgeInput=>q 3 0 2) z d (continuous_apply _).continuousAt (continuous_apply _).continuousAt (op _ _ _) _ _
   unfold trueSignedFourHodgeAnswer
   apply ContinuousAt.continuousWithinAt
   exact (((dr 1).abs.add (dr 2).abs).add (((op 2 i j).sub (continuousAt_const.mul (((op 3 0 0).mul (op 1 i j)).add ((op 3 0 1).mul (dr 1))))).abs)).add
     (((dr 2).sub (continuousAt_const.mul (((op 3 0 0).mul (dr 1)).sub ((op 3 0 1).mul (op 1 i j)))))).abs
 have hb(i j:Ix4):∃c:ℝ,∀z∈S,trueSignedFourHodgeAnswer z i j≤c:=by
   obtain ⟨c,h⟩:=(sc.image_of_continuousOn (hc i j)).bddAbove
   exact ⟨c,fun z hz=>h (mem_image_of_mem _ hz)⟩
 choose W w using hb
 let C:=∑i:Ix4,∑j:Ix4,max 0 (W i j)
 have cp:0≤C:=Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>le_max_left _ _))
 refine ⟨C,cp,?_⟩;intro g F K a b σ sign bd ha hm det i j J Z
 let raw:FourMatrix:=fun _ n=>if n=0 then a else if n=1 then b else σ
 let x:TrueFourHodgeInput:=![g,F,K,raw]
 have hu:|σ|≤B:=by rcases sign with rfl|rfl <;>simpa using B₁
 have each(k u v:Ix4):|x k u v|≤B:=by
   fin_cases k
   · exact (bd u v).1
   · exact (bd u v).2.1
   · exact (bd u v).2.2
   · change |raw u v|≤B
     dsimp only [raw];split_ifs <;>assumption
 have hx:x∈S:=⟨⟨fun k u v=>(abs_le.mp (each k u v)).1,fun k u v=>(abs_le.mp (each k u v)).2⟩,det⟩
 have hh:trueSignedFourHodgeAnswer x i j≤C:=by
   refine ((w i j x hx).trans (le_max_right 0 (W i j))).trans ?_
   exact (Finset.single_le_sum (f:=fun n:Ix4=>max 0 (W i n)) (fun _ _=>le_max_left _ _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f:=fun m:Ix4=>∑n:Ix4,max 0 (W m n)) (fun _ _=>Finset.sum_nonneg (fun _ _=>le_max_left _ _)) (Finset.mem_univ i))
 change |J|+|Z|+|K i j-2*(a*F i j+b*J)|+|Z-2*(a*J-b*F i j)|≤C at hh
 have h1:=abs_nonneg J;have h2:=abs_nonneg Z
 have h3:=abs_nonneg (K i j-2*(a*F i j+b*J));have h4:=abs_nonneg (Z-2*(a*J-b*F i j))
 constructor;·linarith only [hh,h2,h3,h4]
 constructor;·linarith only [hh,h1,h3,h4]
 constructor <;>linarith only [hh,h1,h2,h3,h4]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.uniform_material_four_metric_and_Komar_entries_with_a_genuine_negative_determinant_margin_bound_both_true_Maxwell_corrected_Killing_reads_for_either_orientation
