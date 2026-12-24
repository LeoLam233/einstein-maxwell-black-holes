import C30RTod5TheLiteralHarmonicStationaryTubeHasItsOwnInvertibleOriginalReadAndBothPhysicalClockCovectorsR5
import C30RSeatEndsTheOriginalDegenerateScaledCorotatingEventReadsItsOwnRegisteredStationaryTimeAsTheExactFirstCovectorDividedByItsTrueScaleOnTheWholePositiveGermR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

theorem the_zero_section_and_full_stationary_transport_of_the_same_extreme_cap_identify_its_comparison_clock_with_the_literal_global_product_time_on_every_deep_genuine_event
 {C:Type*}(N:RestActualOriginalPhysicalEndReceipt H τ)(P:StationaryFlow C)(up:Bool)
 (E₀:ℝ→ℝ→C→M)(q:ℝ→C→OrbitSpace H.flow H.outside)(l η:ℝ)(ep:0<η)
 (edge:∀s>l,∀y:C,(N.product (0,q s y)).val=E₀ (Real.exp (-s)) 0 y)
 (flight:let σ:ℝ:=if up then 1 else -1
  ∀r∈Ioo (0:ℝ) η,∀t y,H.flow.eval t (E₀ r 0 y)=E₀ r (σ*t) (P.eval (σ*t) y)):
 ∃b>0,∀x∈Ioo (0:ℝ) b,∀v y,E₀ x v y∈H.outside ∧
 c30rTod5OriginalADMAffineClock N (E₀ x v y)=orientedStationaryTime up v:=by
 classical
 let σ:ℝ:=if up then 1 else -1
 refine ⟨min η (Real.exp (-l)),lt_min ep (Real.exp_pos _),?_⟩
 intro x hx v y
 have small:x∈Ioo (0:ℝ) η:=⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
 have cmp:=Real.log_lt_log hx.1 (hx.2.trans_le (min_le_right _ _))
 rw [Real.log_exp] at cmp
 have late:l< -Real.log x:=by linarith
 let y₀:=P.eval (-v) y
 have ce:(N.product (0,q (-Real.log x) y₀)).val=E₀ x 0 y₀:=by
   simpa only [neg_neg,Real.exp_log hx.1] using edge (-Real.log x) late y₀
 have sign:σ*(σ*v)=v:=by cases up <;> simp [σ]
 have back:P.eval v y₀=y:=by
   change P.eval v (P.eval (-v) y)=y
   rw [←P.add,add_neg_cancel,P.zero]
 have mv:=flight x small (σ*v) y₀
 change H.flow.eval (σ*v) (E₀ x 0 y₀)=E₀ x (σ*(σ*v)) (P.eval (σ*(σ*v)) y₀) at mv
 rw [sign,back] at mv
 have actual:(N.product (σ*v,q (-Real.log x) y₀)).val=E₀ x v y:=by
   rw [N.flow,ce];exact mv
 refine ⟨actual ▸ (N.product (σ*v,q (-Real.log x) y₀)).property,?_⟩
 rw [←actual,N.flow]
 obtain ⟨z₀,aff⟩:=c30rTod5_the_actual_original_ADM_product_clock_is_affine_and_zero_on_its_own_chosen_cut N
 rw [aff,z₀,add_zero]
 cases up <;>simp [σ,orientedStationaryTime]

theorem the_actual_charged_Gaussian_writer_of_the_matched_extreme_cap_reads_the_literal_global_stationary_product_clock_before_rescaling_without_choosing_a_second_density
 {C:Type*}[TopologicalSpace C][CompactSpace C](N:RestActualOriginalPhysicalEndReceipt H τ)(P:StationaryFlow C)(up:Bool)
 (j:ℝ→ℝ×C→M)(Γ:C→ℝ)(gc:Continuous Γ)(gp:∀y,0<Γ y)(Φ:C×ℝ→C)
 (init:∀y,Φ (y,0)=y)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))
 (q:ℝ→C→OrbitSpace H.flow H.outside)(l η:ℝ)(ep:0<η):
 let E₀:=fun (x v:ℝ)(θ:C)=>let y:=Φ (θ,-Real.log x);j (Γ y*x) (v-1/x,y)
 (∀s>l,∀y:C,(N.product (0,q s y)).val=E₀ (Real.exp (-s)) 0 y)→
 (let σ:ℝ:=if up then 1 else -1
  ∀r∈Ioo (0:ℝ) η,∀t y,H.flow.eval t (E₀ r 0 y)=E₀ r (σ*t) (P.eval (σ*t) y))→
 ∃w>0,∀r∈Ioo (0:ℝ) w,∀v y,j r (v,y)∈H.outside ∧
 c30rTod5OriginalADMAffineClock N (j r (v,y))=orientedStationaryTime up (v+Γ y/r):=by
 intro E₀ edge flight
 obtain ⟨b,bp,base⟩:=the_zero_section_and_full_stationary_transport_of_the_same_extreme_cap_identify_its_comparison_clock_with_the_literal_global_product_time_on_every_deep_genuine_event N P up E₀ q l η ep edge flight
 have cc:Continuous (fun y=> (Γ y)⁻¹):=gc.inv₀ (fun y=>(gp y).ne')
 obtain ⟨A,hA⟩:=(isCompact_range cc).bddAbove
 let G:=max A 0+1
 have Gp:0<G:=by have z:=le_max_right A (0:ℝ);dsimp [G];linarith
 refine ⟨b/G,div_pos bp Gp,?_⟩
 intro r hr v y
 let x:=r/Γ y
 have xp:0<x:=div_pos hr.1 (gp y)
 have ib:(Γ y)⁻¹≤G:=((hA ⟨y,rfl⟩).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
 have xb:x<b:=by
   change r/Γ y<b
   rw [div_eq_mul_inv];exact (mul_le_mul_of_nonneg_left ib hr.1.le).trans_lt ((lt_div_iff₀ Gp).mp hr.2)
 let θ:=Φ (y,Real.log x)
 have ret:Φ (θ,-Real.log x)=y:=by change Φ (Φ (y,Real.log x),-Real.log x)=y;rw [←grp,add_neg_cancel,init]
 have rr:Γ y*x=r:=by dsimp [x];field_simp [(gp y).ne']
 have vx:1/x=Γ y/r:=by dsimp [x];field_simp [hr.1.ne',(gp y).ne']
 have eq:E₀ x (v+Γ y/r) θ=j r (v,y):=by
   change j (Γ (Φ (θ,-Real.log x))*x) (v+Γ y/r-1/x,Φ (θ,-Real.log x))=_
   rw [ret,rr,vx,add_sub_cancel_right]
 simpa only [eq] using base x ⟨xp,xb⟩ (v+Γ y/r) θ
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_zero_section_and_full_stationary_transport_of_the_same_extreme_cap_identify_its_comparison_clock_with_the_literal_global_product_time_on_every_deep_genuine_event
#print axioms EMClassification.C30RSeatEnds.the_actual_charged_Gaussian_writer_of_the_matched_extreme_cap_reads_the_literal_global_stationary_product_clock_before_rescaling_without_choosing_a_second_density
