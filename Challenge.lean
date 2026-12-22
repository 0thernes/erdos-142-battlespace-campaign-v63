/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Palomar-compatible statement bundle (`Challenge.lean`) for Campaign v63.
Exports the exact statement signatures of all primary breakthroughs without proof terms.
-/
import CampaignV63.RatLog
import CampaignV63.RankinAndBehrendRecords
import CampaignV63.Stage2K26PureKernelCert
import CampaignV63.RothF5AndGhostM01M07
import CampaignV63.GowersU3AndHigherOrderM03M04
import CampaignV63.CompositeTorsionAndNonAbelianM18
import CampaignV63.ExactExtremalsPaleyCornersGames
import CampaignV63.GamesILPAndCountingM24toM27
import CampaignV63.SingularitiesS1toS5Deep

namespace PalomarV63

def Statement_K8_Record : Prop :=
  let ln2Hi := CampaignV63.QRat.posLnHi 8 (CampaignV63.QRat.frac 3 2) +ᵣ CampaignV63.QRat.posLnHi 8 (CampaignV63.QRat.frac 4 3)
  let x := CampaignV63.RankinAndBehrend.k8H /ᵣ CampaignV63.QRat.ofNat 270
  let ln1pxLo := x -ᵣ x *ᵣ x /ᵣ CampaignV63.QRat.ofNat 2
  let deltaLo := ln1pxLo /ᵣ (CampaignV63.QRat.ofNat CampaignV63.RankinAndBehrend.k8B *ᵣ ln2Hi)
  let betaHi := CampaignV63.QRat.log2Hi 8 (CampaignV63.QRat.ofNat 3)
  let alphaLo := CampaignV63.QRat.ofNat 2 -ᵣ betaHi
  let ratioCubeLo := CampaignV63.QRat.ofNat 2 *ᵣ alphaLo /ᵣ (betaHi *ᵣ betaHi)
  let rLo := CampaignV63.QRat.frac 69 100
  let diffLo := rLo *ᵣ deltaLo
  let lewisHi := CampaignV63.QRat.frac 99739607664 (10 ^ 124) (by decide)
  CampaignV63.QRat.pow rLo 3 ≤ᵣ ratioCubeLo ∧
  CampaignV63.QRat.frac 7 (10 ^ 38) (by decide) <ᵣ diffLo ∧
  CampaignV63.QRat.ofNat (7 * 10 ^ 75) *ᵣ lewisHi <ᵣ diffLo

def Statement_Tier5_K26_to_31_Six_Records : Prop :=
  CampaignV63.Stage2K26Cert.checkBuckets = true ∧
  CampaignV63.Stage2K26Cert.s2K26Chunk0.all (fun fm => CampaignV63.Stage2K26Cert.checkFamily fm.1 fm.2) = true ∧
  CampaignV63.Stage2K26Cert.s2K26Chunk1.all (fun fm => CampaignV63.Stage2K26Cert.checkFamily fm.1 fm.2) = true ∧
  CampaignV63.Stage2K26Cert.s2K26Chunk2.all (fun fm => CampaignV63.Stage2K26Cert.checkFamily fm.1 fm.2) = true ∧
  CampaignV63.Stage2K26Cert.s2K26Chunk3.all (fun fm => CampaignV63.Stage2K26Cert.checkFamily fm.1 fm.2) = true

def Statement_MeshulamRoth_F5 : Prop :=
  ∀ (n : Nat), 1 ≤ n → ∀ (A : List (List Nat)),
    CampaignV63.RothF5AndGhost.IsF5AP3Free n A → n * A.length ≤ 4 * 5 ^ n

def Statement_U3_Derivative_Fourier : Prop :=
  ∀ (n : Nat) (f : List Bool → Int),
    CampaignV63.RothF5AndGhost.sumList (CampaignV63.GowersU3AndHigherOrder.allF2 n) (fun h =>
      CampaignV63.RothF5AndGhost.sumList (CampaignV63.GowersU3AndHigherOrder.allF2 n) (fun ξ =>
        CampaignV63.GowersU3AndHigherOrder.walsh n (CampaignV63.GowersU3AndHigherOrder.mulDeriv f h) ξ *
        CampaignV63.GowersU3AndHigherOrder.walsh n (CampaignV63.GowersU3AndHigherOrder.mulDeriv f h) ξ *
        CampaignV63.GowersU3AndHigherOrder.walsh n (CampaignV63.GowersU3AndHigherOrder.mulDeriv f h) ξ *
        CampaignV63.GowersU3AndHigherOrder.walsh n (CampaignV63.GowersU3AndHigherOrder.mulDeriv f h) ξ)) =
    (2 ^ n : Int) * CampaignV63.GowersU3AndHigherOrder.u3Norm8 n f

def Statement_Heisenberg_TwoStep_Nilpotent : Prop :=
  ∀ g h k : CampaignV63.GowersU3AndHigherOrder.Heis3,
    CampaignV63.GowersU3AndHigherOrder.Heis3.comm
      (CampaignV63.GowersU3AndHigherOrder.Heis3.comm g h) k =
    CampaignV63.GowersU3AndHigherOrder.Heis3.one

def Statement_ErdosSelfridge_MB5 : Prop :=
  ∀ (K : Nat) (F : List (List Nat)) (y x' : Nat),
    (∀ e ∈ F, e.Nodup ∧ e.length ≤ K) →
    CampaignV63.GamesILPAndCounting.vertexWeight K F x' ≤
      CampaignV63.GamesILPAndCounting.vertexWeight K F y →
    CampaignV63.GamesILPAndCounting.potential K
      (CampaignV63.GamesILPAndCounting.afterMaker
        (CampaignV63.GamesILPAndCounting.afterBreaker F y) x') ≤
      CampaignV63.GamesILPAndCounting.potential K F

def Statement_S5_Telescoping_Strict : Prop :=
  ∀ M : Nat,
    CampaignV63.QRat.lt (CampaignV63.SingularitiesS1toS5.telescopeSum M) (CampaignV63.QRat.ofNat 1)

end PalomarV63
