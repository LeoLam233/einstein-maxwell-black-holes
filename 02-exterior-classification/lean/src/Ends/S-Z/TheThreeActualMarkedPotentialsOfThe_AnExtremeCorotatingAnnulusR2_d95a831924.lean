import C30RSeatEndsTheThreeLiteralADMErnstPotentialsOfTheSameRotatingExtremeBlackHoleEndConvergeInAllTrueSpacetimeJetsOnTheWholeInfiniteTimeLineOfEveryFixedPhysicalRatioAnnulus
import C30RSeatEndsTheActualRescaledAnnulusSharesItsCompactSlabJetRatesWithEveryTrueTimeOnTheSameSpatialAnnulusBecauseThePhysicalPeriodShrinksToZeroR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Matrix Manifold
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RC" => (ModelWithCorners.prod RModel PC)
local notation "RRC" => (ModelWithCorners.prod RModel RC)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]


theorem the_original_extreme_corotating_writer_has_uniform_bounds_for_the_homogeneously_normalized_electric_magnetic_and_twist_potentials_of_the_same_marked_end_on_every_true_time
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (up:Bool)(T:ℝ)(ch:ChartedSpace Y ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(q:ℝ×↥c.val)→TVec (V q))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0)
 (period:∃s>0,∀x∈c.val,F s x=x)
 (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z):
 letI:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
  let QH:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(w:ℝ×↥c.val)=>QH.actualExpBase (V w,r • N w)
 ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:↥c.val→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (invariant:∀s x,Γ (D.P.eval s x)=Γ x)
 (W:(x:↥c.val)→TangentSpace PC x)(Φ:↥c.val×ℝ→↥c.val)
 (read:∀i y:↥c.val,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(init:∀x,Φ (x,0)=x)
 (curve:∀x,IsMIntegralCurve (fun s:ℝ=>Φ (x,s)) W)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t)) (Γinv:∀s y,Γ (Φ (y,s))=Γ y)(per:∃a>0,∀x,Φ (x,a)=x),

 ∀(i:↥c.val)(K:Set (ℝ×Y)),IsCompact K→K⊆Ioi (0:ℝ)×ˢ(chartAt Y i).target→
 ∃η>0,∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈K→
 let x:=originalChargedScaledCorotatingEvent j i Γ Φ ε z
 |adm.a⁻¹*adm.electric x|≤B ∧ |adm.a⁻¹*adm.magnetic x|≤B ∧ |adm.a⁻¹^2*adm.twist x|≤B:=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q j A owns Γ gs gp pde inv W Φ read sm init curve grp Γinv per i K kc good
 obtain ⟨_,_,_,_,g,smooth,_,_,_,_,_,rates⟩:=the_three_original_ADM_gauged_electric_magnetic_and_twist_potentials_have_uniform_linear_jet_errors_on_all_true_times_of_the_same_normalized_corotating_annulus adm R c D up T ch u V N model period cycles A owns Γ gs gp pde inv W Φ read sm init curve grp Γinv per
 obtain ⟨k,co⟩:=c.property
 have ck:connectedComponent k=c.val:=co
 have geo:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 k
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (ck ▸ geo.2.1)
 obtain ⟨η,ep,uniform⟩:=rates i K kc good
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let vals:=fun ε z=>(adm.electric (X ε z),adm.magnetic (X ε z),adm.twist (X ε z))
 have eval(π:V₃→ℝ)(cont:Continuous π)(kind:π=Prod.fst ∨ π=(fun q=>q.2.1) ∨ π=(fun q=>q.2.2)):
  ∃B:ℝ,∀ε∈Ioo (0:ℝ) (min η 1),∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈K→|π (vals ε z)|≤B:=by
    obtain ⟨L,lp,step⟩:=uniform π kind []
    have tr:Continuous (fun y:↥c.val=>|π (g (0,0,y))|):=(cont.comp (smooth.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).abs
    obtain ⟨m,hi⟩:=(isCompact_range tr).bddAbove
    refine ⟨m+L,?_⟩
    intro ε he z hz
    let y:=(chartAt Y i).symm (chargedGaussianAngleProjection z)
    have jit:|π (vals ε z)-π (g (0,0,y))|≤L*ε:=step ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ z hz
    have zero:|π (g (0,0,y))|≤m:=hi (mem_range_self y)
    have aux:=abs_add_le (π (vals ε z)-π (g (0,0,y))) (π (g (0,0,y)))
    rw [sub_add_cancel] at aux
    linarith only [jit,zero,aux,(mul_le_mul_of_nonneg_left (he.2.le.trans (min_le_right η 1)) lp).trans_eq (mul_one L)]
 obtain ⟨a,ea⟩:=eval Prod.fst continuous_fst (Or.inl rfl)
 obtain ⟨b,ma⟩:=eval (fun q=>q.2.1) (continuous_fst.comp continuous_snd) (Or.inr (Or.inl rfl))
 obtain ⟨c,tw⟩:=eval (fun q=>q.2.2) (continuous_snd.comp continuous_snd) (Or.inr (Or.inr rfl))
 let F:=max 0 (max (|adm.a⁻¹| * a) (max (|adm.a⁻¹| * b) (|adm.a⁻¹^2| * c)))
 refine ⟨min η 1,lt_min ep zero_lt_one,F,le_max_left _ _,?_⟩
 intro ε he z hz x
 simp only [abs_mul]
 refine ⟨((mul_le_mul_of_nonneg_left (ea ε he z hz) (abs_nonneg _)).trans (le_max_left _ _)).trans (le_max_right _ _),?_,?_⟩
 · exact (((mul_le_mul_of_nonneg_left (ma ε he z hz) (abs_nonneg _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
 · exact (((mul_le_mul_of_nonneg_left (tw ε he z hz) (abs_nonneg _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_extreme_corotating_writer_has_uniform_bounds_for_the_homogeneously_normalized_electric_magnetic_and_twist_potentials_of_the_same_marked_end_on_every_true_time
