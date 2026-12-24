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

/-- Read the actual installed point (including either seam), rather than assuming
the old and new charts and the rescaled test point agree. The actual physical
time origin remains free: at this representative only the *relative* time is zero. -/
theorem every_real_point_in_its_registered_inner_switch_room_owns_its_literal_scaled_preimage_in_both_transition_charts_and_its_actual_old_log_and_mark
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
 (θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω){φ:I→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
 {Λ:Type*}[Fintype Λ](R:C30RTod5ActualSameTruncationShellRoster A L Λ)
 (j:Σ i,J i)(home:Bool×Q)(g:ℝ)(gp:0<g)(shape:∀s,(p j.1) s=g*(Real.exp (-s)-Real.exp (-(c j.1))))
 (x:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)))
 (xs:x∈R.physicalRoom (.switch j home))
 (a:OpenPartialHomeomorph (Y j.1) Ω)(P:StationaryFlow (Y j.1)):
 let C:=A.closedWrittenDoubleCover.repackNative L
 let y:=(C.chart (.inr j)) x
 let b:=(L.symm y).1
 let old:=(θ j.1 j.2).symm (L.symm y).2
 let ε:=c30rTod5OriginalRatioScale false (c j.1)
 let r:=c30rTod5NativeSignedAffineRadius false ε g b
 let sign:ℝ:=if b<0 then -1 else 1
 let z:=originalClosedPowerAxisPoint (r/ε)
 let center:=a old
 let n:=center+ε • (axisRead 2 z,axisRead 3 z)
 let u:=P.eval (-(axisRead 0 z)) (a.symm n)
 let w:=L (sign*g*ε*((axisRead 1 z)-1/4),θ j.1 j.2 u)
 (g*(ε/4)≤|b|)→(|b|≤g*(3*ε/4))→ old∈a.source→
 z∈originalClosedPowerAxisWindow ∧ |sign|=1 ∧ axisRead 0 z=0 ∧ ε*(axisRead 1 z)=r ∧
 r∈Icc (ε/2) ε ∧ 0<r ∧ n=center ∧ n∈a.target ∧ u=old ∧ u∈(θ j.1 j.2).source ∧
 (e j.1) x.val.2.val=(-Real.log r,old) ∧ w=y ∧ w∈(C.chart (.inr j)).target ∧
 w∈C.trueTransitionDomain (.inr j) (.inl home) ∧ (C.chart (.inr j)).symm w=x ∧ (C.chart (.inr j)).symm w∈R.physicalRoom (.switch j home):=by
 intro C y b old ε r sign z center n u w lo hi inside
 have εp:0<ε:=by change 0<4*Real.exp (-(c j.1));positivity
 have point:=a_point_of_the_installed_two_sided_closed_inner_band_has_its_exact_scaled_ratio_in_the_single_compact_test_window_and_recovers_its_literal_signed_radius ε g b εp gp lo hi
 obtain ⟨hz,sg,zt,zr,za,bstep,bounds,rp⟩:=point
 have source:x∈(C.chart (.inr j)).source:=R.physicalRoom_home (.switch j home) xs
 have target:y∈(C.chart (.inr j)).target:=(C.chart (.inr j)).map_source source
 have orig:x∈(C.chart (.inl home)).source:=(R.physicalRoom_old home (.switch j home) (by trivial)) xs
 have back:(C.chart (.inr j)).symm y=x:=(C.chart (.inr j)).left_inv source
 have decode:=c30rTod5_each_inner_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius e c p θ D L A dom read j g gp shape y target
 have ht:(L.symm y).2∈(θ j.1 j.2).target:=decode.2.2.1
 have yold:old∈(θ j.1 j.2).source:=(θ j.1 j.2).map_target ht
 have da:(axisRead 2 z,axisRead 3 z)=(0:Ω):=za
 have te:axisRead 0 z=0:=zt
 have nc:n=center:=by dsimp only [n];rw [da,smul_zero,add_zero]
 have uc:u=old:=by dsimp only [u];rw [nc,te,neg_zero,P.zero,a.left_inv inside]
 have we:w=y:=by
   change L (sign*g*ε*((z 1)-1/4),θ j.1 j.2 u)=y
   rw [bstep,uc,(θ j.1 j.2).right_inv ht]
   exact L.apply_symm_apply y
 have ocoord:(e j.1) x.val.2.val=(-Real.log r,old):=by
   change (e j.1) x.val.2.val=(-Real.log (c30rTod5NativeSignedAffineRadius false ε g (L.symm y).1),(θ j.1 j.2).symm (L.symm y).2)
   have eo:=decode.2.2.2.2.1
   change (e j.1) ((C.chart (.inr j)).symm y).val.2.val=(-Real.log (c30rTod5NativeSignedAffineRadius false ε g (L.symm y).1),(θ j.1 j.2).symm (L.symm y).2) at eo
   rw [back] at eo
   exact eo
 have cross:y∈C.trueTransitionDomain (.inr j) (.inl home) :=by
   refine ⟨target,?_⟩
   change (C.chart (.inr j)).symm y∈(C.chart (.inl home)).source
   rw [back];exact orig
 refine ⟨hz,sg,zt,zr,bounds,rp,nc,nc.symm ▸ a.map_source inside,uc,uc.symm ▸ yold,ocoord,we,?_,?_,?_,?_⟩
 · rwa [we]
 · rwa [we]
 · rwa [we]
 · rwa [we,back]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_real_point_in_its_registered_inner_switch_room_owns_its_literal_scaled_preimage_in_both_transition_charts_and_its_actual_old_log_and_mark
