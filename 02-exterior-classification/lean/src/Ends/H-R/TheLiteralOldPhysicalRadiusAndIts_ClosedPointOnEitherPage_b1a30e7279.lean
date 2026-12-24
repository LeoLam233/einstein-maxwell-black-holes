import C30RSeatEndsTheRealNormalizedExtremeSwitchHasItsUnroundedRadiusOnAnActualOpenNeighborhoodOfEveryPointOfItsClosedPhysicalRatioAnnulusOnEachGenuineSignedPage
import C30RSeatEndsEveryActualClosedInnerSwitchPointHasItsGenuineSignedPageRatioInOneFixedCompactTimeZeroWindowAndShrinksIntoTheOriginalPhysicalNormalRoomR2
import C30RTod5EachTrueSignedInnerCoordinateReadsTheLiteralOldOrbitByItsOwnUnroundedPhysicalRadiusOnItsEntireOpenGerm
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.RestHarmonic Tod3.StationaryRicci
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ×ℝ
variable {Q I:Type*}[TopologicalSpace Q][T2Space Q][ChartedSpace SpaceModel Q][Fintype I]
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}

theorem each_actual_signed_receiver_at_either_seam_of_the_same_original_filling_reads_its_literal_old_radius_and_orbit_chart_on_one_true_open_four_germ
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
 (θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω){φ:I→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
 (j:Σ i,J i)(g:ℝ)(gp:0<g)(shape:∀s,(p j.1) s=g*(Real.exp (-s)-Real.exp (-(c j.1))))
 (side:ℝ)(sd:|side|=1)(Z:E→SpaceModel)(z:E)(zc:ContinuousAt Z z):
 let C:=A.closedWrittenDoubleCover.repackNative L
 let ε:=c30rTod5OriginalRatioScale false (c j.1)
 let pts:=fun w:E=>(C.chart (.inr j)).symm (Z w)
 (Z z∈(C.chart (.inr j)).target) → axisRead 1 z∈Icc (1/2:ℝ) 1 →
 (∀w,(L.symm (Z w)).1=side*g*ε*(axisRead 1 w-1/4)) →
 ∀ᶠ w in 𝓝 z,
   pts w∈(C.chart (.inr j)).source ∧ C.chart (.inr j) (pts w)=Z w ∧
   c30rTod5PhysicalSignedEndRadius ε ((pts w).val.1/g)=ε*axisRead 1 w ∧
   c30rTod5NativeSignedAffineRadius false ε g (pts w).val.1=ε*axisRead 1 w ∧
   (pts w).val.2.val∈(e j.1).source ∧
   (e j.1) (pts w).val.2.val=(-Real.log (ε*axisRead 1 w),(θ j.1 j.2).symm (L.symm (Z w)).2):=by
 intro C ε pts tgt window radial
 have ep:0<ε:=by change 0<4*Real.exp (-(c j.1));positivity
 let u:=fun w:E=>side*g*ε*(axisRead 1 w-1/4)
 have absu(w:E)(hw:0<axisRead 1 w-1/4):|u w|=g*ε*(axisRead 1 w-1/4):=by
   simp only [u,abs_mul,sd,one_mul,abs_of_pos gp,abs_of_pos ep,abs_of_pos hw]
 have hu:0<axisRead 1 z-1/4:=by linarith [window.1]
 have lo:g*(if false then ε else ε/4)≤|u z|:=by
   rw [absu z hu];simp only [Bool.false_eq_true,if_false]
   have m:=mul_le_mul_of_nonneg_left (show (1/4:ℝ)≤axisRead 1 z-1/4 by linarith [window.1]) (mul_pos gp ep).le
   linarith
 have hi:|u z|≤g*(if false then 2*ε else 3*ε/4):=by
   rw [absu z hu];simp only [Bool.false_eq_true,if_false]
   have m:=mul_le_mul_of_nonneg_left (show axisRead 1 z-1/4≤(3/4:ℝ) by linarith [window.2]) (mul_pos gp ep).le
   linarith
 have unround: c30rTod5NativeSignedRoundedRadius false ε g =ᶠ[𝓝 (u z)] c30rTod5NativeSignedAffineRadius false ε g:=
   (c30rTod5_the_true_physical_switch_on_either_page_reads_the_unrounded_native_radius_and_its_actual_signed_derivative false ε g (u z) ep gp lo hi).2.2.2.1
 have uc:Continuous u:=continuous_const.mul ((axisRead (1:Ix4)).continuous.sub continuous_const)
 have localP:∀ᶠ w in 𝓝 z,0<axisRead 1 w-1/4:=
   ((axisRead (1:Ix4)).continuous.sub continuous_const).continuousAt.tendsto (lt_mem_nhds hu)
 have live:=zc.eventually ((C.chart (.inr j)).open_target.mem_nhds tgt)
 filter_upwards [unround.comp_tendsto uc.continuousAt.tendsto,localP,live] with w ur pos tw
 have back:C.chart (.inr j) (pts w)=Z w:=(C.chart (.inr j)).right_inv tw
 have realξ:(L.symm (Z w)).1=(pts w).val.1:=by
   rw [←back]
   change (L.symm (L (A.writtenDoubleChart (.inr j) (pts w)))).1=(pts w).val.1
   rw [L.symm_apply_apply];rfl
 have ξ:(pts w).val.1=u w:=realξ.symm.trans (radial w)
 have aff:c30rTod5NativeSignedAffineRadius false ε g (u w)=ε*axisRead 1 w:=by
   change ε/4+|u w|/g=_
   rw [absu w pos]
   field_simp [gp.ne'];ring
 have dec:=c30rTod5_each_inner_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius e c p θ D L A dom read j g gp shape (Z w) tw
 refine ⟨(C.chart (.inr j)).map_target tw,back,?_,?_,dec.2.2.2.1,?_⟩
 · rw [ξ];exact ur.trans aff
 · rwa [ξ]
 · have e₀:=dec.2.2.2.2.1
   change (e j.1) (pts w).val.2.val=(-Real.log (c30rTod5NativeSignedAffineRadius false ε g (L.symm (Z w)).1),(θ j.1 j.2).symm (L.symm (Z w)).2) at e₀
   rwa [radial w,aff] at e₀
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_actual_signed_receiver_at_either_seam_of_the_same_original_filling_reads_its_literal_old_radius_and_orbit_chart_on_one_true_open_four_germ
