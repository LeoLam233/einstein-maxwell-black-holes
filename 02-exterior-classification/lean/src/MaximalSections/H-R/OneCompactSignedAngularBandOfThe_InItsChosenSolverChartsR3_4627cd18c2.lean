import C30RTod5TheTrueClosedParameterAndMovingOriginalAngularBandGiveJointContinuousIntrinsicDirectionalPairsR2
import C30RTod5TheActualTemporalJoinBandsPayBothRadialFutureDirectionsFromTheirOwnTrueColumnsR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap TopologicalSpace
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {Q J C E : Type*} [TopologicalSpace Q]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : Q→ℝ}
variable [TopologicalSpace C] [ChartedSpace E C] [Nonempty C] [CompactSpace C]
variable [IsManifold (𝓘(ℝ,E)) ∞ C]
local notation "Iang" => (𝓘(ℝ,E))
local notation "Iband" => (RModel.prod Iang)
local notation "Icurve" => 𝓘(ℝ,ℝ×ℝ)

private theorem c30rTod5_compactBand_shifted_phase_derivative
    (P : StationaryFlow C)
    (PS : ContMDiff Iband Iang ∞ (fun z : ℝ×C=>P.eval z.1 z.2))
    (p : C) (t : ℝ) :
    mfderiv RModel Iang (fun a : ℝ=>P.eval a p) t (1:ℝ)=
      mfderiv RModel Iang (fun a : ℝ=>P.eval a (P.eval t p)) 0 (1:ℝ) := by
  let f := fun a : ℝ=>P.eval a (P.eval t p)
  let d := fun a : ℝ=>a-t
  have fs : ContMDiff RModel Iang ∞ f := PS.comp (contMDiff_id.prodMk contMDiff_const)
  have dD : HasFDerivAt d (ContinuousLinearMap.id ℝ ℝ) t :=
    (hasFDerivAt_id t).sub_const t
  have eq : (fun a : ℝ=>P.eval a p)=f∘d := by
    funext a
    change P.eval a p=P.eval (a-t) (P.eval t p)
    rw [←P.add,sub_add_cancel]
  rw [eq,mfderiv_comp _ (fs.contMDiffAt.mdifferentiableAt (by simp)) dD.hasMFDerivAt.mdifferentiableAt,
    dD.hasMFDerivAt.mfderiv]
  change mfderiv RModel Iang f (t-t) (1:ℝ)=_
  rw [sub_self]



private theorem c30rTod5_native_phase_radial_column_add (J : SpaceModel→L[ℝ]SpaceModel)
    (v w : SpaceModel) (h : ℝ) :
    actualAxisRepack.symm ((1:ℝ),J (v+h • w))=
      actualAxisRepack.symm ((1:ℝ),J v)+h • actualAxisRepack.symm ((0:ℝ),J w) := by
  have P : ((1:ℝ),J (v+h • w))=((1:ℝ),J v)+h • ((0:ℝ),J w) := by
    apply Prod.ext
    · change (1:ℝ)=1+h*0
      simp
    · change J (v+h • w)=J v+h • J w
      exact (J.map_add v (h • w)).trans (congrArg (fun a=>J v+a) (J.map_smul h w))
  exact (congrArg actualAxisRepack.symm P).trans
    (by simp only [map_add,map_smul])

set_option maxHeartbeats 0 in
/-- Both genuine radial velocities are paid in the already selected
native charts of the real family. The cutoff and compact band are
the same when the graph or the physical parameter is varied. -/
theorem c30rTod5_one_true_compact_rotating_band_pays_both_native_future_radial_directions_for_every_actual_parameter
    {I : Type*} (B : ActualPhysicalDoubleChartCover d I SpaceModel)
    {S : Set ℝ} (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) B S)
    (Sc : IsCompact S) (Sn : S.Nonempty) :
    let X := ActualFillingDouble d
    let _ : ChartedSpace SpaceModel X := B.sameChartedSpace d
    let _ : IsManifold CutModel ∞ X := B.sameDoubleIsManifold d
    ∀ (A : ActualSpatialMetricAtlas X) (F : C30RTod5ActualSameFillingSharpFamily A)
      (j : X→I) (chart : ∀ p,A.chart p=B.chart (j p))
      (same : ∀s∈S,∀ p y,F.G s p y=W.actualTensor s (j p) y)
      (frame : ∀s∈S,∀ p y,y∈(A.chart p).target→
        ∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
          ∀u v,actualFillingPair4 (F.G s p y) u v=graphMinkowskiPair (L u) (L v))
      (P : StationaryFlow C) (PS : ContMDiff Iband Iang ∞ (fun z : ℝ×C=>P.eval z.1 z.2))
      (D : ℝ×C→X) (U : Opens (ℝ×C))
      (all : ∀ (r : ℝ) (y : C),r∈Icc (0:ℝ) 1→(r,y)∈U)
      (DS : ContMDiffOn Iband CutModel ∞ D U)
      (m : ℝ→ℝ) (ms : ContDiff ℝ ∞ m)
      (T : ∀s∈S,∀q : ℝ×C,q.1∈Icc (0:ℝ) 1→
        ((F.G s (D q) (A.chart (D q) (D q)))⁻¹) 0 0<0),
    let Y (y : C) : E := mfderiv RModel Iang (fun t : ℝ=>P.eval t y) 0 (1:ℝ)
    let K (q : ℝ×C) : (ℝ×E)→L[ℝ]SpaceModel := mfderiv Iband CutModel D q
    (∀s∈S,∀q : ℝ×C,q.1∈Icc (0:ℝ) 1→
      let v := ((1:ℝ),(-m q.1) • K q (0,Y q.2))
      c30rTod5ActualSharpSignedPathPair B W s (D q) v v<0) →
    let Ξ (p : C) (z : ℝ×ℝ) := D (z.2,P.eval z.1 p)
    ∃ ε>0,∀s∈S,∀ (N : C30RTod5PhysicalFutureAffineColumn A F s)
      (p : C) (θ r : ℝ),r∈Icc (0:ℝ) 1→∀ h : ℝ,|h|≤ε→
      let x := Ξ p (θ,r)
      let JD := mfderiv Icurve CutModel (Ξ p) (θ,r)
      let e := A.chart x
      let y := e x
      let G := (F.nativeSharp s).metricAt 0 x
      let z := actualFillingNativeADMRead x y
      let J₀ := mfderiv CutModel CutModel e x
      let v := actualAxisRepack.symm ((1:ℝ),J₀ ((-m r) • JD (1,0)+h • JD (0,1)))
      let w := actualAxisRepack.symm ((1:ℝ),N.v x y)
      chartB G z v v<0 ∧ chartB G z v w<0 := by
  classical
  intro X inst mani A F j chart same frame P PS D U all DS m ms T Y K timelike Ξ
  letI : ChartedSpace SpaceModel X := inst
  letI : IsManifold CutModel ∞ X := mani
  let O₀ : Set (ℝ×C) := Icc 0 1×ˢuniv
  let R (q : ℝ×C) : SpaceModel := K q (1,0)
  let angular (q : ℝ×C) : SpaceModel := K q (0,Y q.2)
  let V (q : ℝ×C) : SpaceModel := (-m q.1) • angular q
  let X₀ := fun (q : ℝ×C) => D q
  let G : (ℝ×(ℝ×C))→Cov2 := fun a=>(F.nativeSharp a.1).metricAt 0 (X₀ a.2)
  let x := fun (a : ℝ×(ℝ×C))=>X₀ a.2
  let e := fun (a : ℝ×(ℝ×C))=>A.chart (x a)
  let y := fun (a : ℝ×(ℝ×C))=>e a (x a)
  let z := fun (a : ℝ×(ℝ×C))=>actualFillingNativeADMRead (x a) (y a)
  let H (a : ℝ×(ℝ×C)) : SpaceModel→L[ℝ]SpaceModel := mfderiv CutModel CutModel (e a) (x a)
  let U₀ := fun (a : ℝ×(ℝ×C))=>actualAxisRepack.symm ((1:ℝ),H a (V a.2))
  let U₁ := fun (a : ℝ×(ℝ×C))=>actualAxisRepack.symm ((0:ℝ),H a (R a.2))
  let O := S×ˢO₀
  have Oc : IsCompact O := Sc.prod (isCompact_Icc.prod isCompact_univ)
  obtain ⟨s₀,hs₀⟩ := Sn
  have On : O.Nonempty := ⟨(s₀,0,Classical.choice inferInstance),hs₀,⟨le_rfl,zero_le_one⟩,mem_univ _⟩
  have yt (a : ℝ×(ℝ×C)) : y a∈(e a).target := (e a).map_source (A.memSource (x a))
  have wr (a : ℝ×(ℝ×C)) (ha : a∈O) :
      G a (z a) = W.actualTensor a.1 (j (x a)) (y a) :=
    (F.nativeSharpReadsAllOriginalMetricSlots a.1 0 (x a) (y a)).trans (same a.1 ha.1 (x a) (y a))
  have sym (a : ℝ×(ℝ×C)) (ha : a∈O) : (G a (z a)).transpose=G a (z a) := by
    rw [wr a ha,←same a.1 ha.1 (x a) (y a)]
    exact F.symmetric a.1 (x a) (y a) (yt a)
  have eq (a : ℝ×(ℝ×C)) (ha : a∈O) (u v : ℝ×SpaceModel) :
      chartB (G a) (z a) (actualAxisRepack.symm (u.1,H a u.2)) (actualAxisRepack.symm (v.1,H a v.2)) =
      c30rTod5ActualSharpSignedPathPair B W a.1 (x a) u v := by
    have src : x a∈(B.chart (j (x a))).source := (chart (x a)) ▸ (A.memSource (x a))
    have read := c30rTod5_the_intrinsic_sharp_path_pair_reads_any_actual_material_chart
      B W a.1 ha.1 (x a) (j (x a)) src u v
    have sy (i k : Ix4) : G a (z a) i k=G a (z a) k i :=
      congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i k) (sym a ha).symm
    rw [←c30rLead14_filling_pair_reads_the_same_symmetric_written_matrix _ _ _ _ sy,wr a ha]
    dsimp only [H,e,y]
    rw [chart (x a)]
    exact read.symm
  have tm (a : ℝ×(ℝ×C)) (ha : a∈O) : ((G a (z a))⁻¹) 0 0<0 := by
    change (((F.nativeSharp a.1).metricAt 0 (x a) (actualFillingNativeADMRead (x a) (y a)))⁻¹) 0 0<0
    rw [F.nativeSharpReadsAllOriginalMetricSlots]
    exact T a.1 ha.1 a.2 ha.2.1
  have lor (a : ℝ×(ℝ×C)) (ha : a∈O) :
      IsUnit (G a (z a)).det ∧ (G a (z a)).transpose=G a (z a) ∧
      ∃L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀u v,chartB (G a) (z a) u v=graphMinkowskiPair (L u) (L v) := by
    refine ⟨?_,sym a ha,?_⟩
    · refine isUnit_iff_ne_zero.mpr ?_
      rw [wr a ha,←same a.1 ha.1 (x a) (y a)]
      exact (F.negative a.1 (x a) (y a) (yt a)).ne
    · obtain ⟨L,read⟩ := frame a.1 ha.1 (x a) (y a) (yt a)
      refine ⟨L,fun u v=>?_⟩
      have sy (i k : Ix4) : G a (z a) i k=G a (z a) k i :=
        congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i k) (sym a ha).symm
      rw [←c30rLead14_filling_pair_reads_the_same_symmetric_written_matrix _ _ _ _ sy]
      change actualFillingPair4 ((F.nativeSharp a.1).metricAt 0 (x a)
        (actualFillingNativeADMRead (x a) (y a))) u v=_
      rw [F.nativeSharpReadsAllOriginalMetricSlots]
      exact read u v
  let c₀ := fun a=>chartB (G a) (z a) (U₀ a) (U₀ a)
  let c₁ := fun a=>chartB (G a) (z a) (U₀ a) (U₁ a)
  let c₂ := fun a=>chartB (G a) (z a) (U₁ a) (U₁ a)
  let P₀ (b : ℝ) (a : ℝ×(ℝ×C)) := c30rTod5ActualSharpSignedPathPair B W a.1 (x a)
    (1,V a.2+b • R a.2) (1,V a.2+b • R a.2)
  have Pc (b : ℝ) : ContinuousOn (P₀ b) O :=
    c30rTod5_the_actual_parameter_and_signed_angular_band_have_a_joint_continuous_intrinsic_path_square
      B W P PS D U (fun q hq=>all q.1 q.2 hq.1) DS m ms b
  have poly (a : ℝ×(ℝ×C)) (ha : a∈O) (b : ℝ) :
      P₀ b a=c₀ a+2*b*c₁ a+b^2*c₂ a := by
    have h := (eq a ha (1,V a.2+b • R a.2) (1,V a.2+b • R a.2)).symm
    change P₀ b a=_ at h
    rw [h]
    have col : actualAxisRepack.symm ((1:ℝ),H a (V a.2+b • R a.2))=U₀ a+b • U₁ a :=
      c30rTod5_native_phase_radial_column_add (H a) (V a.2) (R a.2) b
    have pairSym : chartB (G a) (z a) (U₁ a) (U₀ a)=c₁ a :=
      c30rLead14_written_symm_of_same_matrix (G a) (z a) (U₁ a) (U₀ a)
        (fun i k=>(congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i k) (sym a ha)).symm)
    rw [col]
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,pairSym,c₀,c₁,c₂]
    ring
  have C₀ : ContinuousOn c₀ O := (Pc 0).congr (fun a ha=>by simpa using (poly a ha 0).symm)
  have C₁ : ContinuousOn c₁ O := (((Pc 1).sub (Pc (-1))).div_const 4).congr (fun a ha=>by
    change c₁ a=(P₀ 1 a-P₀ (-1) a)/4
    rw [poly a ha 1,poly a ha (-1)]
    ring)
  have C₂ : ContinuousOn c₂ O :=
    ((((Pc 1).add (Pc (-1))).sub (continuousOn_const.mul (Pc 0))).div_const 2).congr (fun a ha=>by
      change c₂ a=(P₀ 1 a+P₀ (-1) a-2*P₀ 0 a)/2
      rw [poly a ha 1,poly a ha (-1),poly a ha 0]
      ring)
  have price (a : ℝ×(ℝ×C)) (ha : a∈O) : c₀ a<0 := by
    have neg := timelike a.1 ha.1 a.2 ha.2.1
    have E := eq a ha (1,V a.2) (1,V a.2)
    exact E.trans_lt neg
  have timeCol (a : ℝ×(ℝ×C)) (_ha : a∈O) : U₀ a 0=1 ∧ U₁ a 0=0 :=
    ⟨(c30rLead14_actualAxisRepack_symm_reads_all_slots ((1:ℝ),H a (V a.2))).1,
      (c30rLead14_actualAxisRepack_symm_reads_all_slots ((0:ℝ),H a (R a.2))).1⟩
  obtain ⟨ε,ep,reserve⟩:= c30rTod5_one_actual_compact_temporal_band_gives_both_signed_real_future_radial_velocities
    O Oc On G z U₀ U₁ lor tm timeCol price C₀ C₁ C₂
  let b (p : C) (z : ℝ×ℝ) : ℝ×C := (z.2,P.eval z.1 p)
  have S (p : C) : ContMDiff Icurve Iband ∞ (b p) := by
    have pf : ContMDiff Icurve RModel ∞ (fun z : ℝ×ℝ=>z.1) := contMDiff_iff_contDiff.mpr contDiff_fst
    have ps : ContMDiff Icurve RModel ∞ (fun z : ℝ×ℝ=>z.2) := contMDiff_iff_contDiff.mpr contDiff_snd
    exact ps.prodMk (PS.comp (pf.prodMk contMDiff_const))
  have xd (p : C) (θ r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
      let Db : (ℝ×ℝ)→L[ℝ]SpaceModel := mfderiv Icurve CutModel (D∘b p) (θ,r)
      Db (1,0)=angular (r,P.eval θ p) ∧ Db (0,1)=R (r,P.eval θ p) := by
    let q := (r,P.eval θ p)
    let v := fun a : ℝ=>P.eval a p
    have vs : ContMDiff RModel Iang ∞ v := PS.comp (contMDiff_id.prodMk contMDiff_const)
    have vD : MDifferentiableAt RModel Iang v θ := vs.contMDiffAt.mdifferentiableAt (by simp)
    have fstD : HasMFDerivAt Icurve RModel (fun z : ℝ×ℝ=>z.1) (θ,r) (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
      (hasFDerivAt_fst (p:=(θ,r))).hasMFDerivAt
    have sndD : HasMFDerivAt Icurve RModel (fun z : ℝ×ℝ=>z.2) (θ,r) (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      (hasFDerivAt_snd (p:=(θ,r))).hasMFDerivAt
    have line := vD.hasMFDerivAt.comp (θ,r) fstD
    have D_b : HasMFDerivAt Icurve Iband (b p) (θ,r)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((mfderiv RModel Iang v θ).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ))) :=
      sndD.prodMk line
    have D_D : MDifferentiableAt Iband CutModel D q :=
      (DS.contMDiffAt (U.isOpen.mem_nhds (all r (P.eval θ p) hr))).mdifferentiableAt (by simp)
    have hD : HasMFDerivAt Iband CutModel D (b p (θ,r)) (K q) := D_D.hasMFDerivAt
    have hcomp := (hD.comp (θ,r) D_b).mfderiv
    dsimp only
    erw [hcomp]
    change (K q (0,mfderiv RModel Iang v θ (1:ℝ))=angular q) ∧ (K q (1,mfderiv RModel Iang v θ 0)=R q)
    rw [c30rTod5_compactBand_shifted_phase_derivative P PS p θ,map_zero]
    exact ⟨rfl,rfl⟩
  refine ⟨ε,ep,?_⟩
  intro s hs N p θ r hr h Hh
  let a : ℝ×(ℝ×C) := (s,r,P.eval θ p)
  have ha : a∈O := ⟨hs,hr,mem_univ _⟩
  obtain ⟨u₀,u₁⟩ := xd p θ r hr
  change mfderiv Icurve CutModel (Ξ p) (θ,r) (1,0)=K a.2 (0,Y a.2.2) at u₀
  change mfderiv Icurve CutModel (Ξ p) (θ,r) (0,1)=R a.2 at u₁
  dsimp only
  rw [u₀,u₁]
  have col : actualAxisRepack.symm ((1:ℝ),H a (V a.2+h • R a.2))=U₀ a+h • U₁ a :=
    c30rTod5_native_phase_radial_column_add (H a) (V a.2) (R a.2) h
  have pay := reserve a ha h Hh
  let w := actualAxisRepack.symm ((1:ℝ),N.v (x a) (y a))
  have reading : w 0=1 := (c30rLead14_actualAxisRepack_symm_reads_all_slots ((1:ℝ),N.v (x a) (y a))).1
  have neg : chartB (G a) (z a) w w<0 := N.actualTimelike (x a) (y a) (yt a)
  change chartB (G a) (z a) (actualAxisRepack.symm ((1:ℝ),H a (V a.2+h • R a.2)))
    (actualAxisRepack.symm ((1:ℝ),H a (V a.2+h • R a.2)))<0 ∧
    chartB (G a) (z a) (actualAxisRepack.symm ((1:ℝ),H a (V a.2+h • R a.2))) w<0
  rw [col]
  exact ⟨pay.1,pay.2.2 w (reading.symm ▸ zero_lt_one) neg⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_true_compact_rotating_band_pays_both_native_future_radial_directions_for_every_actual_parameter
