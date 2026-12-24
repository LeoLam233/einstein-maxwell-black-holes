import C30RTod5TheSameActualNormalizedExtremeEndOfTheNativeOldBookPaysItsWholeOriginalLogarithmicJacobiLapseTraceR4
import C30RSeatEndsTheThreeLiteralADMErnstPotentialsOfTheSameRotatingExtremeBlackHoleEndConvergeInAllTrueSpacetimeJetsOnTheWholeInfiniteTimeLineOfEveryFixedPhysicalRatioAnnulus

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds WedgeEdge
open ClassificationInput Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.StationaryTransform
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V₃" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- Uniformly bound the same three ADM scalars read in the actual
charged Gaussian, at real arbitrary material times and a fixed
bounded ratio. The true ADM periodic function on one compact
slab supplies the bound; no extension of a spacetime event or
new angular potential is selected. -/
theorem c30rTod5_one_actual_charged_extreme_writer_pays_uniform_original_electric_magnetic_and_twist_sizes_on_every_true_small_ratio_window_and_at_all_times
    {time:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H time)(Qe:ActualNormalizedErnstPotentials H)
    (aeq:adm.electric=Qe.a)(beq:adm.magnetic=Qe.b)(teq:adm.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)
    (up:Bool)(T:ℝ)(per:∃t>0,∀y∈c.val,P t y=y)
    (D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(p:ℝ×↥c.val)→TVec (V p))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
    (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z)
    (write:ℝ→↥c.val→M):
    letI:=ch
    letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
    ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H J i)
      (Γ:↥c.val→ℝ)(drift:(y:↥c.val)→TangentSpace I₂ y)(Φ:↥c.val×ℝ→↥c.val),
    OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R c D J write ch A Γ drift Φ→
    ∀L>0,∃η>0,∃C≥0,
      ∀ε∈Ioo (0:ℝ) η,∀i:↥c.val,∀z:E,axisRead 1 z∈Ioo (0:ℝ) L→
       let x:=originalChargedScaledCorotatingEvent J i Γ Φ ε z
       |Qe.a x|≤C ∧ |Qe.b x|≤C ∧ |Qe.ψ x|≤C:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
 obtain ⟨x,hx⟩:=c.property
 have cx:connectedComponent x=c.val:=hx
 have fam:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cx ▸ fam.2.1)
 letI:Nonempty ↥c.val:=⟨⟨x,cx ▸ mem_connectedComponent⟩⟩
 letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 letI:T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
 letI:T2Space ↥c.val:=inferInstanceAs (T2Space ↥c.val)
 letI:ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp (cx ▸ fam.2.2.1)
 letI:SecondCountableTopology ↥c.val:=ChartedSpace.secondCountable_of_sigmaCompact Ω (M:=↥c.val)
 letI:MeasurableSpace ↥c.val:=borel _
 letI:BorelSpace ↥c.val:=⟨rfl⟩
 intro J A Γ drift Φ complete L lp
 obtain ⟨rooms,gs,gp,pde,bal,invP,rad,rW,φS,φ0,φcurve,φadd,φΓ,φiso,φper,φmodel,comm,wr⟩:=complete
 obtain ⟨p,pp,δ,δp,g,gS,actual,period,_,_,_,_⟩:=
   the_three_original_ADM_gauged_electric_magnetic_and_twist_potentials_have_uniform_linear_jet_errors_on_all_true_times_of_the_same_normalized_corotating_annulus
    adm R c D up T ch u V N model per cycles A rooms Γ gs gp pde invP drift Φ rW φS φ0 φcurve φadd φΓ φper
 let K:Set (ℝ×(ℝ×↥c.val)):=Icc (0:ℝ) δ×ˢ(Icc (0:ℝ) p×ˢuniv)
 have Kc:IsCompact K:=isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)
 let price:ℝ×(ℝ×ℝ)→ℝ:=fun u=>max |u.1| (max |u.2.1| |u.2.2|)
 have pc:Continuous price:=continuous_fst.abs.max ((continuous_fst.comp continuous_snd).abs.max
   ((continuous_snd.comp continuous_snd).abs))
 obtain ⟨B,bP⟩:=Kc.bddAbove_image (pc.comp gS.continuous).continuousOn
 obtain ⟨a,aP⟩:=(isCompact_range gs.continuous).bddAbove
 let A₀:=max 0 a+1
 have A₀p:0<A₀:=by dsimp only [A₀];positivity
 have A₀max(y:↥c.val):Γ y≤A₀:=(aP (mem_range_self y)).trans
   ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
 let η:=δ/(A₀*L)
 have ηp:0<η:=div_pos δp (mul_pos A₀p lp)
 refine ⟨η,ηp,max 0 B,le_max_left _ _,?_⟩
 intro ε he i z hz
 let v:=originalLinearPhaseReading z
 let r:=ε*v.2.1
 let y:=Φ ((chartAt Ω i).symm v.2.2,-Real.log r)
 let u:=v.1/ε-1/r
 let s:=Γ y*r
 have rpos:0<r:=mul_pos he.1 hz.1
 have s0:0<s:=mul_pos (gp y) rpos
 have bound:s<δ:=by
   have h:ε*(A₀*L)<δ:=(lt_div_iff₀ (mul_pos A₀p lp)).mp he.2
   have q:s≤A₀*(ε*L):=mul_le_mul (A₀max y) (mul_le_mul_of_nonneg_left hz.2.le he.1.le) rpos.le A₀p.le
   exact q.trans_lt (by simpa only [mul_left_comm,←mul_assoc] using h)
 let j:ℤ:=⌊u/p⌋
 let w:=u-(j:ℝ)*p
 have lo:(j:ℝ)*p≤u:=(le_div_iff₀ pp).mp (Int.floor_le _)
 have hi:u<((j:ℝ)+1)*p:=(div_lt_iff₀ pp).mp (Int.lt_floor_add_one _)
 have H:(s,w,y)∈K:=⟨⟨s0.le,bound.le⟩,⟨by dsimp only [w];linarith only [lo],
   by dsimp only [w];nlinarith only [hi]⟩,mem_univ _⟩
 have gper:Function.Periodic (fun t:ℝ=>g (s,t,y)) p:=fun t=>period s t y
 have same:g (s,w,y)=g (s,u,y):=gper.sub_int_mul_eq (x:=u) j
 have pb:price (g (s,u,y))≤max 0 B:=by
   rw [←same]
   exact (bP (mem_image_of_mem _ H)).trans (le_max_right _ _)
 have eq:g (s,u,y)=(Qe.a (J s (u,y)),Qe.b (J s (u,y)),Qe.ψ (J s (u,y))):=by
   simpa only [aeq,beq,teq] using actual s ⟨s0,bound⟩ u y
 rw [eq] at pb
 have priceOut:=max_le_iff.mp pb
 have priceOut':=max_le_iff.mp priceOut.2
 exact ⟨priceOut.1,priceOut'.1,priceOut'.2⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_actual_charged_extreme_writer_pays_uniform_original_electric_magnetic_and_twist_sizes_on_every_true_small_ratio_window_and_at_all_times
