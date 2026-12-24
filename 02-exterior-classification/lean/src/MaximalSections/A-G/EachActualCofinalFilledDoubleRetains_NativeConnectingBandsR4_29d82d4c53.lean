import C30RTod5TheActualConnectingBandKeepsItsExactLongCoordinateAndTrueClippedPhysicalHeightOnTheSameOriginalAngularBand
import C30RTod5TheActualMatchedOriginalClockAndItsOwnEndPhasesPayOneWholeTrueCofinalPhysicalFillingFamilyR2

namespace EMClassification.Tod4
open Set Function Filter Topology
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {Q:Type*}[TopologicalSpace Q][ChartedSpace SpaceModel Q][IsManifold CutModel ∞ Q]
variable {I:Type*} [Fintype (Option I)] {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=I))
local notation "Aw" => (Σ j:Idx,Ang j)

/-- Attach the actual smooth long paths to exactly the already installed
physical cap. The same angular label and the literal signed distance
are retained all the way back to the fixed earlier original rim; there
is no extra model and no extra doubled orbit space here. -/
theorem c30rTod5_each_actual_physical_cap_family_can_read_its_long_real_signed_bands_at_any_fixed_earlier_original_rim
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(b c h:Idx→ℝ)
    (rh:∀i,B.base i<h i)(hb:∀i,h i≤b i)(bc:∀i,b i+1+Real.log 8<c i)
    (apart:Pairwise (Disjoint on (fun i=>(B.log i).source)))
    (φ:Idx→ℝ→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(v:Idx→ℝ)
    (price:∀i,Continuous (φ i) ∧ StrictAnti (φ i) ∧ φ i (c i)=0 ∧ φ i (b i)=1 ∧ (p i).source=Ioi (b i) ∧ ∀x,p i x=φ i x)
    (ratio:∀i x,let σ:ℝ:=if c30rTod5IsOriginalAFLabel i then 1 else -1
        p i x=v i*(Real.exp (σ*x)-Real.exp (σ*c i)))
    (X:C30RTod5SamePhysicalCutRadius B.log c φ)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L Idx)
    (enter:∀p (q:c30rTod5SameOriginalCut B.log c),0<X.radius q.val→q.val∈(extChartAt CutModel p).source→q∈(A.core p).source)
    (native:∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)
    (side:∀i,R.side i=Subtype.val ⁻¹' (B.log i).source)
    (scale:∀i,
      let g:=(c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c i) (b i))⁻¹
      let eps:=c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c i)
      R.hiOpen i=g*(if c30rTod5IsOriginalAFLabel i then 5*eps/2 else eps))
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)
    (cod:∀j,(A.terminal j).target=(fun z:Ici (0:ℝ)×Ω=>(z.1.val,z.2)) ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).target)
    (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val):
    letI:=B.ch
    let K:=c30rTod5SameOriginalCut B.log c
    let d:=X.radius∘(Subtype.val:K→Q)
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:ChartedSpace SpaceModel (ActualFillingDouble d):=C.sameChartedSpace d
    ∃ (_long:∀i,C30RTod5PhysicalLongRadialBand (φ i) (p i) ((B.base i+h i)/2) (b i) (c i))
      (U:Set K)(G:∀i,ℝ×Ang i→ActualFillingDouble d)(O:∀i,TopologicalSpace.Opens (ℝ×Ang i)),
        IsCompact U ∧ U⊆R.baseClosedᶜ ∧
        (Subtype.val : K→Q) '' U=c30rTod5SameOriginalCut B.log h ∧
        (∀i,Icc (0:ℝ) 1×ˢ(univ:Set (Ang i))⊆O i ∧
          ContMDiffOn (RModel.prod 𝓘(ℝ,Nov i)) CutModel ∞ (G i) (O i)) ∧
        (∀i y,(G i (0,y)).val.2∈U ∧ (G i (1,y)).val.2=(G i (0,y)).val.2) ∧
        (∀i (q:K),q.val∈(B.log i).source→(B.log i q.val).1=h i→
          let y:=(B.log i q.val).2
          G i (0,y)=actualFillingDoubleIncl d true q ∧ G i (1,y)=actualFillingDoubleIncl d false q) ∧
        (∀ x:ActualFillingDouble d,x.val.2∈U ∨ ∃ (i:Idx) (z:ℝ×Ang i),z.1∈Icc (0:ℝ) 1 ∧ G i z=x) ∧
        (∀i z,z∈O i→
          let a:=(_long i).ψ (h i)*(1-2*z.1)
          |a|<1 ∧ (G i z).val.2.val=(B.log i).symm ((_long i).extended.symm |a|,z.2) ∧
          (G i z).val.1=(if 0≤a then 1 else -1)*min 1 ((_long i).factor*|a|)):=by
  classical
  letI:=B.ch
  intro K d C
  letI:ChartedSpace SpaceModel (ActualFillingDouble d):=C.sameChartedSpace d
  let b₀(i:Idx):ℝ:=(B.base i+h i)/2
  have eb(i:Idx):B.base i<b₀ i:=by dsimp [b₀];linarith only [rh i]
  have ib(i:Idx):b₀ i<h i:=by dsimp [b₀];linarith only [rh i]
  have l8:0<Real.log (8:ℝ):=Real.log_pos (by norm_num)
  have cc(i:Idx):b i<c i:=by linarith only [bc i,l8]
  have eq(i:Idx)(x:ℝ):p i x=φ i x:=(price i).2.2.2.2.2 x
  have rφ(i:Idx)(x:ℝ):
      let σ:ℝ:=if c30rTod5IsOriginalAFLabel i then 1 else -1
      φ i x=v i*(Real.exp (σ*x)-Real.exp (σ*c i)) :=(eq i x).symm.trans (ratio i x)
  have s0(i:Idx):(p i).source=Ioi (b i):=(price i).2.2.2.2.1
  have one(i:Idx):φ i (b i)=1:=(price i).2.2.2.1
  have ant(i:Idx):StrictAnti (φ i):=(price i).2.1
  have lo(i:Idx):R.hi i<1:=by
    let h':=b i+1/2
    have a:b i<h':=by dsimp [h'];linarith
    have c':h'+Real.log 8<c i:=by dsimp [h'];linarith only [bc i]
    have S:=c30rTod5_the_true_log_depths_force_the_actual_fixed_ratio_model_band_scales_and_the_same_old_reference_rim
      (c30rTod5IsOriginalAFLabel i) (b i) h' (c i) a c'
    exact ((R.hiLtOpen i).trans_le (scale i).le).trans
      (S.2.2.2.2.2.2.2.2.1.trans S.2.2.2.2.2.2.2.2.2.1)
  have data(i:Idx):Nonempty (C30RTod5PhysicalLongRadialBand (φ i) (p i) (b₀ i) (b i) (c i)):=
    c30rTod5_the_same_logarithmic_end_has_a_long_physical_gap_to_any_fixed_earlier_head
      (c30rTod5IsOriginalAFLabel i) (b₀ i) (b i) (c i) ((ib i).trans_le (hb i)) (cc i)
      (φ i) (p i) (v i) (one i) (ant i) (s0 i) (eq i) (rφ i)
  let P(i:Idx):C30RTod5PhysicalLongRadialBand (φ i) (p i) (b₀ i) (b i) (c i):=(data i).some
  obtain ⟨V,dV,readV⟩:=c30rTod5_the_long_actual_band_from_any_fixed_rim_has_one_smooth_writer_in_the_original_filled_double
    B.log B.base b₀ b c eb (fun i=>(ib i).trans_le (hb i)) cc B.target B.invSmooth apart φ p price P X
    B.angle (fun i y=>⟨y,B.angleCover i y⟩) B.angleSmooth L A enter native dom read
  obtain ⟨U,G,O,uc,keep,reg,room,front,ends,cover,readG⟩:=
    c30rTod5_the_two_ended_actual_long_band_cover_keeps_its_exact_signed_physical_coordinate_and_each_literal_angular_label
      B.log B.base b₀ h b c eb ib hb cc B.target apart φ p (fun i=>⟨ant i,one i⟩) P X A L R side lo V dV readV
  refine ⟨P,U,G,O,uc,keep,reg,room,front,ends,cover,?_⟩
  intro i z Z
  exact ⟨(readG i z Z).1,(readG i z Z).2.1,(readG i z Z).2.2.1⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_actual_physical_cap_family_can_read_its_long_real_signed_bands_at_any_fixed_earlier_original_rim
