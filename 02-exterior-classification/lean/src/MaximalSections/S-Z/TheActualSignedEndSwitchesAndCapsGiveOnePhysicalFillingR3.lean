import C30RTod5RealAnnularCutoffUsesTheSameStationaryTransitionAndActualShiftR3
import C30RTod5PhysicalFillingFromOneActualChartPerPieceR4

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {B I L : Type*} [TopologicalSpace B] {d : B→ℝ}

/-- These are the three types of open pieces on each literal copy, not
additional intermediate copies of the original orbit space. The end
label is kept through both the switch and the signed cap. -/
inductive ActualC30RNativeFillKind (L : Type*) where
  | original
  | switch (endLabel : L)
  | cap (endLabel : L)

def ActualC30RNativeFillKind.hasRaw : ActualC30RNativeFillKind L→Prop
  | .original | .switch _ => True
  | .cap _ => False

def ActualC30RNativeFillKind.modelLabel : ActualC30RNativeFillKind L→Option L
  | .original => none
  | .switch l | .cap l => some l

def C30RTod5WrittenLorentzTensor (G : Matrix Ix4 Ix4 ℝ) : Prop :=
  G.det<0 ∧ G.transpose=G ∧ ∃ F : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
    ∀ u v,actualFillingPair4 G u v=graphMinkowskiPair (F u) (F v)

def C30RTod5WrittenTemporalTensor (G : Matrix Ix4 Ix4 ℝ) : Prop :=
  C30RTod5WrittenLorentzTensor G ∧ (G⁻¹) 0 0<0

/-- Primitive physical inputs only: the raw tensor on retained and
switching pieces, the very same signed end model on the transition
and cap, and one bounded radial cutoff. The only derivative data on
overlaps are those of the actual stationary chart transition. In
particular the finished cut-off metric and its overlap equations,
chart atlas, inverse-time sign and full parameter family are not
among the inputs. -/
structure C30RTod5PhysicalRawAndModelSource
    (C : ActualPhysicalDoubleChartCover d I SpaceModel) (S : Set ℝ) (J L : Type*) where
  room : J→Set (ActualFillingDouble d)
  openRoom : ∀ j,IsOpen (room j)
  home : J→I
  atHome : ∀ j,room j⊆(C.chart (home j)).source
  cover : ∀ p,∃ j,p∈room j
  kind : J→ActualC30RNativeFillKind L
  G : J→ℝ→SpaceModel→Matrix Ix4 Ix4 ℝ
  M : J→ℝ→SpaceModel→Matrix Ix4 Ix4 ℝ
  cut : J→SpaceModel→ℝ
  s1 : (1:ℝ)∈S
  rawSmooth : ∀ j,(kind j).hasRaw→∀ i k,
    ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>G j z.1 z.2 i k) (S×ˢ(C.chart (home j) '' room j))
  modelSmooth : ∀ j l,(kind j).modelLabel=some l→∀ i k,
    ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>M j z.1 z.2 i k) (S×ˢ(C.chart (home j) '' room j))
  rawFrame : ∀ j,(kind j).hasRaw→∀ s∈S,∀ p∈room j,
    C30RTod5WrittenLorentzTensor (G j s (C.chart (home j) p))
  rawOriginalClock : ∀ j,(kind j).hasRaw→∀ p∈room j,((G j 1 (C.chart (home j) p))⁻¹) 0 0<0
  rawAnnularClock : ∀ j l,kind j=.switch l→∀ s∈S,∀ p∈room j,((G j s (C.chart (home j) p))⁻¹) 0 0<0
  modelTemporal : ∀ j l,(kind j).modelLabel=some l→∀ s∈S,∀ p∈room j,
    C30RTod5WrittenTemporalTensor (M j s (C.chart (home j) p))
  cutSmooth : ∀ j l,kind j=.switch l→ContDiffOn ℝ ∞ (cut j) (C.chart (home j) '' room j)
  cutBounds : ∀ j l,kind j=.switch l→∀ p∈room j,cut j (C.chart (home j) p)∈Icc (0:ℝ) 1
  cutOriginal : ∀ j,kind j=.original→∀ p∈room j,cut j (C.chart (home j) p)=0
  cutCap : ∀ j l,kind j=.cap l→∀ p∈room j,cut j (C.chart (home j) p)=1
  cutSame : ∀ j k p,p∈room j→p∈room k→cut j (C.chart (home j) p)=cut k (C.chart (home k) p)
  sameEnd : ∀ j k (l l' : L) p,p∈room j→p∈room k→
    (kind j).modelLabel=some l→(kind k).modelLabel=some l'→l=l'
  rawSame : ∀ j k,(kind j).hasRaw→(kind k).hasRaw→∀ s∈S,∀ p,p∈room j→p∈room k→
    let A := actualFillingStationaryBlock
      (actualSpatialJacobian (C.trueTransition (home j) (home k)) (C.chart (home j) p))
    G j s (C.chart (home j) p)=A.transpose*G k s (C.chart (home k) p)*A
  modelSame : ∀ j k l,(kind j).modelLabel=some l→(kind k).modelLabel=some l→∀ s∈S,∀ p,p∈room j→p∈room k→
    let A := actualFillingStationaryBlock
      (actualSpatialJacobian (C.trueTransition (home j) (home k)) (C.chart (home j) p))
    M j s (C.chart (home j) p)=A.transpose*M k s (C.chart (home k) p)*A

namespace C30RTod5PhysicalRawAndModelSource
variable {C : ActualPhysicalDoubleChartCover d I SpaceModel} {S : Set ℝ} {J : Type*}

def tensor (W : C30RTod5PhysicalRawAndModelSource C S J L)
    (j : J) (s : ℝ) (y : SpaceModel) : Matrix Ix4 Ix4 ℝ :=
  match W.kind j with
  | .original => W.G j s y
  | .switch _ => c30rTod5GenuineNativeTemporalCutoff (W.G j s y) (W.M j s y) (W.cut j y)
  | .cap _ => W.M j s y

private theorem switchBook (W : C30RTod5PhysicalRawAndModelSource C S J L)
    (j : J) (l : L) (K : W.kind j=.switch l) (s : ℝ) (sS : s∈S)
    (p : ActualFillingDouble d) (P : p∈W.room j) :
    let y := C.chart (W.home j) p
    (W.cut j y=0→W.tensor j s y=W.G j s y) ∧ (W.cut j y=1→W.tensor j s y=W.M j s y) ∧
      C30RTod5WrittenTemporalTensor (W.tensor j s y) := by
  intro y
  have r : (W.kind j).hasRaw := by rw [K]; trivial
  have e : (W.kind j).modelLabel=some l := by rw [K]; rfl
  obtain ⟨dG,sG,F,fG⟩ := W.rawFrame j r s sS p P
  obtain ⟨⟨dM,sM,E,fM⟩,tM⟩ := W.modelTemporal j l e s sS p P
  have q := c30rTod5_native_physical_annular_switch_has_the_exact_two_endpoints_its_own_lorentz_frame_and_temporal_covector
    (W.G j s y) (W.M j s y) (W.cut j y) (W.cutBounds j l K p P)
    (isUnit_iff_ne_zero.mpr (ne_of_lt dG)) (isUnit_iff_ne_zero.mpr (ne_of_lt dM))
    sG sM (W.rawAnnularClock j l K s sS p P) tM F E fG fM
  dsimp only at q
  unfold tensor
  rw [K]
  exact ⟨q.1,q.2.1,⟨q.2.2.1,q.2.2.2.1,q.2.2.2.2.2⟩,q.2.2.2.2.1⟩

/-- Outside of the switch the source selection is literal; in the flat
parts of the cutoff the same two literal identities hold. -/
theorem physicalRawAndModelEndpoints (W : C30RTod5PhysicalRawAndModelSource C S J L)
    (j : J) (s : ℝ) (sS : s∈S) (p : ActualFillingDouble d) (P : p∈W.room j) :
    let y := C.chart (W.home j) p
    ((W.kind j).hasRaw → W.cut j y=0→W.tensor j s y=W.G j s y) ∧
    (∀ l,(W.kind j).modelLabel=some l→W.cut j y=1→W.tensor j s y=W.M j s y) := by
  intro y
  cases H : W.kind j with
  | original =>
    refine ⟨fun _ _=>?_,?_⟩
    · simp [tensor,H]
    · intro l X
      change (none : Option L)=some l at X
      cases X
  | switch l =>
    have h := W.switchBook j l H s sS p P
    exact ⟨fun _=>h.1,fun _ _=>h.2.1⟩
  | cap l =>
    refine ⟨?_,fun _ _ _=>?_⟩
    · intro X
      change False at X
      exact False.elim X
    · simp [tensor,H]

private theorem switchSwitch (W : C30RTod5PhysicalRawAndModelSource C S J L)
    (j k : J) (l l' : L) (K : W.kind j=.switch l) (K' : W.kind k=.switch l')
    (s : ℝ) (sS : s∈S) (p : ActualFillingDouble d) (P : p∈W.room j) (P' : p∈W.room k) :
    let u := C.chart (W.home j) p
    let v := C.chart (W.home k) p
    let A := actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition (W.home j) (W.home k)) u)
    W.tensor j s u=A.transpose*W.tensor k s v*A := by
  intro u v A
  have r : (W.kind j).hasRaw := by rw [K]; trivial
  have r' : (W.kind k).hasRaw := by rw [K']; trivial
  have e : (W.kind j).modelLabel=some l := by rw [K]; rfl
  have e' : (W.kind k).modelLabel=some l' := by rw [K']; rfl
  have lEq := W.sameEnd j k l l' p P P' e e'
  have hG := W.rawSame j k r r' s sS p P P'
  have hM := W.modelSame j k l e (lEq.symm ▸ e') s sS p P P'
  obtain ⟨gD,gS,F,gF⟩ := W.rawFrame j r s sS p P
  obtain ⟨gD',gS',F',gF'⟩ := W.rawFrame k r' s sS p P'
  obtain ⟨⟨mD,mS,X,mX⟩,mT⟩ := W.modelTemporal j l e s sS p P
  obtain ⟨⟨mD',mS',X',mX'⟩,mT'⟩ := W.modelTemporal k l' e' s sS p P'
  have R := c30rTod5_the_actual_native_annular_cutoff_respects_the_real_stationary_overlap_at_every_shift_parameter
    (actualSpatialJacobian (C.trueTransition (W.home j) (W.home k)) u)
    (W.G j s u) (W.M j s u) (W.G k s v) (W.M k s v) (W.cut j u) 1
    (isUnit_iff_ne_zero.mpr (ne_of_lt gD)) (isUnit_iff_ne_zero.mpr (ne_of_lt mD))
    (isUnit_iff_ne_zero.mpr (ne_of_lt gD')) (isUnit_iff_ne_zero.mpr (ne_of_lt mD'))
    gS mS gS' mS' (W.rawAnnularClock j l K s sS p P) mT
    (W.rawAnnularClock k l' K' s sS p P') mT' F X F' X' gF mX gF' mX' hG hM
  change c30rTod5GenuineNativeTemporalCutoff (W.G j s u) (W.M j s u) (W.cut j u) =
    A.transpose*c30rTod5GenuineNativeTemporalCutoff (W.G k s v) (W.M k s v) (W.cut j u)*A at R
  have cut : W.cut j u=W.cut k v := W.cutSame j k p P P'
  conv_rhs at R => rw [cut]
  simpa only [tensor,K,K'] using R

/-- The original raw room, actual scaled switch, and one cap per
original marked end furnish the real native filled atlas. Around
mixed pieces all four metric columns agree, not just the determinant
or the induced three-dimensional metric. -/
def signedPhysicalSeed (W : C30RTod5PhysicalRawAndModelSource C S J L) :
    ActualSignedPhysicalSeedCharts C S J where
  room := W.room
  openRoom := W.openRoom
  home := W.home
  atHome := W.atHome
  cover := W.cover
  g := W.tensor
  smooth j i k := by
    cases H : W.kind j with
    | original =>
      have r : (W.kind j).hasRaw := by rw [H]; trivial
      simpa only [tensor,H] using W.rawSmooth j r i k
    | cap l =>
      have e : (W.kind j).modelLabel=some l := by rw [H]; rfl
      simpa only [tensor,H] using W.modelSmooth j l e i k
    | switch l =>
      have r : (W.kind j).hasRaw := by rw [H]; trivial
      have e : (W.kind j).modelLabel=some l := by rw [H]; rfl
      have Uc : ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>W.cut j z.2)
          (S×ˢ(C.chart (W.home j) '' W.room j)) :=
        (W.cutSmooth j l H).comp contDiffOn_snd (fun _ z=>z.2)
      have Gt (z : ℝ×SpaceModel) (Z : z∈S×ˢ(C.chart (W.home j) '' W.room j)) :
          ((W.G j z.1 z.2)⁻¹) 0 0<0 := by
        obtain ⟨p,P,E⟩ := Z.2
        rw [←E]
        exact W.rawAnnularClock j l H z.1 Z.1 p P
      have Mt (z : ℝ×SpaceModel) (Z : z∈S×ˢ(C.chart (W.home j) '' W.room j)) :
          ((W.M j z.1 z.2)⁻¹) 0 0<0 := by
        obtain ⟨p,P,E⟩ := Z.2
        rw [←E]
        exact (W.modelTemporal j l e z.1 Z.1 p P).2
      have Gd (z : ℝ×SpaceModel) (Z : z∈S×ˢ(C.chart (W.home j) '' W.room j)) :
          (W.G j z.1 z.2).det≠0 := by
        obtain ⟨p,P,E⟩ := Z.2
        rw [←E]
        exact ne_of_lt (W.rawFrame j r z.1 Z.1 p P).1
      have Md (z : ℝ×SpaceModel) (Z : z∈S×ˢ(C.chart (W.home j) '' W.room j)) :
          (W.M j z.1 z.2).det≠0 := by
        obtain ⟨p,P,E⟩ := Z.2
        rw [←E]
        exact ne_of_lt (W.modelTemporal j l e z.1 Z.1 p P).1.1
      have Tout := c30rTod5_the_same_true_end_switch_is_smooth_in_all_parameters_and_all_written_columns
        (S×ˢ(C.chart (W.home j) '' W.room j)) (fun z=>W.G j z.1 z.2) (fun z=>W.M j z.1 z.2)
        (fun z=>W.cut j z.2) Uc (W.rawSmooth j r) (W.modelSmooth j l e) Gd Md Gt Mt i k
      simpa only [tensor,H] using Tout
  frame j s p hs P := by
    cases H : W.kind j with
    | original =>
      have r : (W.kind j).hasRaw := by rw [H]; trivial
      simpa only [tensor,H,C30RTod5WrittenLorentzTensor] using W.rawFrame j r s hs p P
    | cap l =>
      have e : (W.kind j).modelLabel=some l := by rw [H]; rfl
      simpa only [tensor,H,C30RTod5WrittenLorentzTensor] using (W.modelTemporal j l e s hs p P).1
    | switch l =>
      exact (W.switchBook j l H s hs p P).2.2.1
  originalTime j p P := by
    cases H : W.kind j with
    | original =>
      have r : (W.kind j).hasRaw := by rw [H]; trivial
      simpa only [tensor,H] using W.rawOriginalClock j r p P
    | cap l =>
      have e : (W.kind j).modelLabel=some l := by rw [H]; rfl
      simpa only [tensor,H] using (W.modelTemporal j l e 1 W.s1 p P).2
    | switch l =>
      exact (W.switchBook j l H 1 W.s1 p P).2.2.2
  genuineOverlap j k s p hs P Q := by
    let u := C.chart (W.home j) p
    let v := C.chart (W.home k) p
    let A := actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition (W.home j) (W.home k)) u)
    change W.tensor j s u=A.transpose*W.tensor k s v*A
    have D : W.cut j u=W.cut k v := W.cutSame j k p P Q
    have Hj := W.physicalRawAndModelEndpoints j s hs p P
    have Hk := W.physicalRawAndModelEndpoints k s hs p Q
    have raw (e : (W.kind j).hasRaw) (e' : (W.kind k).hasRaw) (z : W.cut j u=0) :
        W.tensor j s u=A.transpose*W.tensor k s v*A := by
      rw [Hj.1 e z,Hk.1 e' (D.symm.trans z)]
      exact W.rawSame j k e e' s hs p P Q
    have md (l l' : L) (e : (W.kind j).modelLabel=some l) (e' : (W.kind k).modelLabel=some l')
        (z : W.cut j u=1) : W.tensor j s u=A.transpose*W.tensor k s v*A := by
      rw [Hj.2 l e z,Hk.2 l' e' (D.symm.trans z)]
      have le := W.sameEnd j k l l' p P Q e e'
      exact W.modelSame j k l e (le.symm ▸ e') s hs p P Q
    have origRaw (o : W.kind j=.original) : (W.kind j).hasRaw := by rw [o]; trivial
    have origRaw' (o : W.kind k=.original) : (W.kind k).hasRaw := by rw [o]; trivial
    have swRaw (l : L) (o : W.kind j=.switch l) : (W.kind j).hasRaw := by rw [o]; trivial
    have swRaw' (l : L) (o : W.kind k=.switch l) : (W.kind k).hasRaw := by rw [o]; trivial
    have swModel (l : L) (o : W.kind j=.switch l) : (W.kind j).modelLabel=some l := by rw [o]; rfl
    have swModel' (l : L) (o : W.kind k=.switch l) : (W.kind k).modelLabel=some l := by rw [o]; rfl
    have capModel (l : L) (o : W.kind j=.cap l) : (W.kind j).modelLabel=some l := by rw [o]; rfl
    have capModel' (l : L) (o : W.kind k=.cap l) : (W.kind k).modelLabel=some l := by rw [o]; rfl
    cases B : W.kind j with
    | original =>
      have z : W.cut j u=0 := W.cutOriginal j B p P
      cases B' : W.kind k with
      | original => exact raw (origRaw B) (origRaw' B') z
      | switch l => exact raw (origRaw B) (swRaw' l B') z
      | cap l => exact False.elim (zero_ne_one ((D.symm.trans z).symm.trans (W.cutCap k l B' p Q)))
    | switch l =>
      cases B' : W.kind k with
      | original => exact raw (swRaw l B) (origRaw' B') (D.trans (W.cutOriginal k B' p Q))
      | switch l' => exact W.switchSwitch j k l l' B B' s hs p P Q
      | cap l' => exact md l l' (swModel l B) (capModel' l' B') (D.trans (W.cutCap k l' B' p Q))
    | cap l =>
      have z : W.cut j u=1 := W.cutCap j l B p P
      cases B' : W.kind k with
      | original => exact False.elim (zero_ne_one ((D.trans (W.cutOriginal k B' p Q)).symm.trans z))
      | switch l' => exact md l l' (capModel l B) (swModel' l' B') z
      | cap l' => exact md l l' (capModel l B) (capModel' l' B') z

end C30RTod5PhysicalRawAndModelSource
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod5PhysicalRawAndModelSource.physicalRawAndModelEndpoints
#print axioms EMClassification.Tod4.C30RTod5PhysicalRawAndModelSource.signedPhysicalSeed
