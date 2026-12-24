import C30RSeatEndsBothPressureAndCurvatureSignsOnEveryActualClosedTransitionOfTheSingleSpecifiedPhysicalCapAreAnIntrinsicTestOfItsSameInstalledCoefficientsAndOldSolverGraphR2
import C30RSeatEndsTwoStrictOldSolverCurvaturesOnEachOriginalRetainedMaterialPointOfItsOwnRegisteredRadialEndAreOneIntrinsicFivePartReceipt
import C30RTod5TheOneActualRoundedOldHeightUsesOneFixedUnroundedPowerFormulaAndEveryGenuineOuterHalfOfItsSignedComparisonR2
namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 [Finite I][Fintype (Option I)] {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q" => C30RBase H
local instance c30rActualOrbitForOldReferenceRim : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
local notation "Idx" => Option I
local notation "Ang" => C30RTod5SharpRimAngle Y
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=I)
local notation "Aw" => (Σ j:Idx,Ang j)
local notation "S₁" => ({(1:ℝ)}:Set ℝ)



/- Select one reference radius and only then the later cut. On every true
point on either compactified sheet, the clipped same material radius and
the one unrounded branch of h give the very same five nonlinear old-solver
tests, including at both numerical ends of the installed switch. -/
set_option maxHeartbeats 0 in
theorem the_actual_old_rounded_barrier_on_its_one_chosen_inner_cap_pays_both_real_solver_curvatures_all_the_way_across_the_closed_switch_and_unchanged_neck_to_its_fixed_reference_sphere
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(i:I)(κ:ℝ):
 letI:ChartedSpace Ω (Y i):=B.ch (some i)
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i)),
 EveryTrueOldClosedTransitionPointOfTheChosenPhysicalCapPaysTheSameFiveSolverTests N Qe B i κ 1 (1/2) (decide (κ=0)) X→
 EachActualOldRetainedPointInAnOriginalRegisteredEndHasBothSignedSolverPressuresAndCurvatures N Qe B.log (some i) 1 (1/2) (decide (κ=0))→
 ∃rMax>0,∀r₀∈Ioc (0:ℝ) rMax,∃εMax>0,
∀(c:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ){φ:Idx→ℝ→ℝ}
 (D:C30RTod5SamePhysicalCutRadius B.log c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val)
 (native:∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)
 (R:C30RTod5ActualSameTruncationShellRoster A L Idx)(tag:R.label=Sigma.fst)
 (P:C30RTod5OriginalAngularCapSeed R S₁)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₁)
 (installed:∀q,W.model q=P.producesIntrinsicCaps.writtenModel q)
 (scale:P.scale (some i)=c30rTod5OriginalRatioScale false (c (some i)))
 (kind:P.kind (some i)=if decide (κ=0) then .degenerate else .nondegenerate)
 (grav:P.κ (some i)=κ)(clock:P.timeUnits (some i)=1)
 (radial:∀s,p (some i) s=P.gapUnits (some i)*(Real.exp (-s)-Real.exp (-(c (some i)))))
 (lo:R.lo (some i)=P.gapUnits (some i)*c30rTod5OriginalRatioScale false (c (some i))/4)
 (hi:R.hi (some i)=3*P.gapUnits (some i)*c30rTod5OriginalRatioScale false (c (some i))/4)
 (fields:∀k y:Y i,let j:Aw:=⟨some i,k⟩;let e:OpenPartialHomeomorph (Y i) Ω:=B.angle (some i) k;y∈e.source→
    P.Γ j (1,e y)=X.Γ y ∧
    P.γ j (1,e y)=(X.γ y).bilinearComp (mfderiv 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) e.symm (e y)) (mfderiv 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) e.symm (e y)) ∧
    P.Y j (1,e y)=mfderiv 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) e y (X.Y y) ∧
    P.W j (1,e y)=mfderiv 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) e y (X.W y))

 (side:R.side (some i)=Subtype.val ⁻¹' (B.log (some i)).source)
 (realGap:φ (some i)=fun s=>P.gapUnits (some i)*(Real.exp (-s)-Real.exp (-(c (some i)))))
 (old:Bool×Q)(terminal:Aw)(h:ℝ→ℝ)(ref:ℝ),
 let ε:=c30rTod5OriginalRatioScale false (c (some i))
 let ρ:=Real.exp (-(c (some i)))
 ε<εMax→ContDiffOn ℝ ∞ h (Ioo (-2*r₀) (2*r₀))→
 EqOn h (fun s:ℝ=>if κ=0 then ref+((ε/4+s)^(-(1/2:ℝ))-r₀^(-(1/2:ℝ))) else ref+(r₀^(1/2:ℝ)-(ε/4+s)^(1/2:ℝ))) (Ioo (3*ε/16) (2*r₀))→
 ∀(x:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q))),
 x.val.2∈R.side (some i)→-Real.log r₀≤((B.log (some i)) x.val.2.val).1→
 R.lo (some i)≤D.radius x.val.2.val→∀j,x∈((A.closedWrittenDoubleCover.repackNative L).chart j).source→
 OriginalActualSolverSignsForTheSameUnroundedOrbitGraphAt W old terminal (B.log (some i)) h ρ x j:=by
 classical
 letI:ChartedSpace Ω (Y i):=B.ch (some i)
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 intro X switch retained
 obtain ⟨δ,dp,sw⟩:=switch
 obtain ⟨r,pr,raw⟩:=retained
 refine ⟨r/2,half_pos pr,?_⟩
 intro r₀ rsize
 refine ⟨min δ r₀,lt_min dp rsize.1,?_⟩
 intro c p φ D L A dom rd native R tag P W inst sc ki grav clk radial lo hi fields side realGap old terminal h ref ε ρ small hs read x inside early after j atx
 let q:=x.val.2.val
 let g:=P.gapUnits (some i)
 let d:=D.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)
 let depth:=((B.log (some i)) q).1
 let radius:=Real.exp (-depth)
 have ep:0<ε:=by change 0<4*Real.exp _;positivity
 have E:ε=4*ρ:=rfl
 have qin:q∈(B.log (some i)).source:=by rwa [side] at inside
 have gg:0<g:=P.gapUnitsPos _
 have clip:D.radius q=min 1 (max 0 (g*(radius-ρ))):=by
   rw [D.exactClippedRadius (some i) q qin,realGap]
 have cutDist:g*ε/4≤D.radius q:=lo ▸ after
 have posD:0<D.radius q:=(div_pos (mul_pos gg ep) (by norm_num)).trans_le cutDist
 have gapPos:0<g*(radius-ρ):=by
   by_contra! non
   rw [clip,max_eq_left non] at posD
   norm_num at posD
 have price:g*(ε/4)≤g*(radius-ρ):=by
   calc
    g*(ε/4)=g*ε/4:=by ring
    _≤D.radius q:=cutDist
    _≤g*(radius-ρ):=(clip.trans_le (min_le_right _ _)).trans (le_of_eq (max_eq_right gapPos.le))
 have hLow:ε/4≤radius-ρ:=le_of_mul_le_mul_left price gg
 have lower:ε/2≤radius:=by linarith only [E,hLow]
 have upper:radius≤r₀:=by
   change Real.exp (-depth)≤r₀
   rw [←Real.exp_log rsize.1]
   apply Real.exp_le_exp.mpr
   change -Real.log r₀≤depth at early
   linarith only [early]
 have sm:radius<r:=upper.trans_lt (rsize.2.trans_lt (half_lt_self pr))
 let offset:=if κ=0 then ref-r₀^(-(1/2:ℝ)) else ref+r₀^(1/2:ℝ)
 obtain ⟨matchH,cent⟩:=c30rTod5_the_exact_rounded_reference_height_has_one_common_unrounded_power_and_its_local_smooth_germ_at_every_actual_switch_or_retained_radius κ ε ρ r₀ ref ep (small.trans_le (min_le_right _ _)) E h hs read
 have compare:EqOn h (fun s:ℝ=>offset+(if decide (κ=0) then (1:ℝ) else -1)*(ρ+s)^(if decide (κ=0) then -(1/2:ℝ) else 1/2)) (Ioo (3*ε/16) (2*r₀)):=by
   by_cases k:κ=0 <;> simpa [offset,k] using matchH
 obtain ⟨valid,smooth⟩:=cent radius ⟨lower,upper⟩
 by_cases inBand:D.radius q≤R.hi (some i)
 · obtain ⟨⟨n,k⟩,pq,lab,live⟩:=(c30rTod5_every_actual_end_point_chooses_its_true_cap_closed_switch_or_strictly_unmodified_room_from_the_same_roster R (some i) x inside).2.1 after inBand
   have eq:n=some i:=by rw [tag] at lab;exact lab
   subst n
   exact sw c p D L A dom rd native R tag P W inst sc ki grav clk radial lo hi fields old terminal k pq x live after inBand (small.trans_le (min_le_left _ _)) h ρ (3*ε/16) (2*r₀) offset valid smooth compare j atx
 · have later:R.hi (some i)<D.radius q:=lt_of_not_ge inBand
   obtain ⟨⟨page,k⟩,idd⟩:=x.property
   have eq:actualFillingDoubleIncl d page k=x:=Subtype.ext idd
   have kEq:k=x.val.2:=congrArg (fun z:ActualFillingDouble d=>z.val.2) eq
   have samePage:actualFillingDoubleIncl d page x.val.2=x:=(congrArg (actualFillingDoubleIncl d page) kEq).symm.trans eq
   have near:(actualFillingDoubleIncl d page x.val.2)∈((A.closedWrittenDoubleCover.repackNative L).chart j).source:=samePage.symm ▸ atx
   have v:=raw (c30rTod5SameOriginalCut B.log c) D.radius L A R W old terminal x.val.2 page qin inside later sm h ρ (3*ε/16) (2*r₀) offset valid smooth compare j near
   exact samePage ▸ v
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_actual_old_rounded_barrier_on_its_one_chosen_inner_cap_pays_both_real_solver_curvatures_all_the_way_across_the_closed_switch_and_unchanged_neck_to_its_fixed_reference_sphere
