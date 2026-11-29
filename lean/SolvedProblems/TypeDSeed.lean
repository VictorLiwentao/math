module

public import SolvedProblems.TypeDJets
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace TypeDEulerian

def seed0 (q t : ℝ) : Jet := (t*(q^2 + 6*q + t*(q^2*t + 4*q^2 + 6*q + 1) + 4) + 1, q^2 + 6*q + t*(3*q^2*t + 8*q^2 + 12*q + 2) + 4)
def seed1 (q t : ℝ) : Jet := (t*(q^2 + 5*q + t*(4*q^2 + 6*q + t*(q^2 + q) + 2) + 4), q^2 + 5*q + t*(8*q^2 + 12*q + t*(3*q^2 + 3*q) + 4) + 4)
def seed2 (q t : ℝ) : Jet := (t*(q^2 + 4*q + t*(4*q^2 + 6*q + t*(q^2 + 2*q) + 4) + 2), q^2 + 4*q + t*(8*q^2 + 12*q + t*(3*q^2 + 6*q) + 8) + 2)
def seed3 (q t : ℝ) : Jet := (t*(q^2 + 3*q + t*(4*q^2 + 6*q + t*(q^2 + 3*q + 1) + 4) + 1), q^2 + 3*q + t*(8*q^2 + 12*q + t*(3*q^2 + 9*q + 3) + 8) + 1)
def seed4 (q t : ℝ) : Jet := (t*(q^3 + 3*q^2 + q + t*(4*q^3 + 6*q^2 + 4*q + t*(q^3 + 3*q^2 + q))), q^3 + 3*q^2 + q + t*(8*q^3 + 12*q^2 + 8*q + t*(3*q^3 + 9*q^2 + 3*q)))
def seed5 (q t : ℝ) : Jet := (t*(2*q^2 + q + t*(4*q^3 + 6*q^2 + 4*q + t*(2*q^3 + 4*q^2 + q))), 2*q^2 + q + t*(8*q^3 + 12*q^2 + 8*q + t*(6*q^3 + 12*q^2 + 3*q)))
def seed6 (q t : ℝ) : Jet := (t*(q^2 + q + t*(2*q^3 + 6*q^2 + 4*q + t*(4*q^3 + 5*q^2 + q))), q^2 + q + t*(4*q^3 + 12*q^2 + 8*q + t*(12*q^3 + 15*q^2 + 3*q)))
def seed7 (q t : ℝ) : Jet := (t*(q + t*(q^3 + 6*q^2 + 4*q + t*(q^3*t + 4*q^3 + 6*q^2 + q))), q + t*(2*q^3 + 12*q^2 + 8*q + t*(4*q^3*t + 12*q^3 + 18*q^2 + 3*q)))

theorem seed_factor (q : ℝ) (hq : 0<q) : 0<7*q^5 + 10*q^4 - 11*q^3 - 12*q^2 + 12*q + 6 := by
  by_cases h : q≤1
  · have hn : 0≤1-q := by linarith
    rw [show 7*q^5 + 10*q^4 - 11*q^3 - 12*q^2 + 12*q + 6=6*q^0*(1-q)^5 + 42*q^1*(1-q)^4 + 96*q^2*(1-q)^3 + 85*q^3*(1-q)^2 + 30*q^4*(1-q)^1 + 12*q^5*(1-q)^0 by ring]
    positivity
  · have hp : 0≤q-1 := by linarith
    rw [show 7*q^5 + 10*q^4 - 11*q^3 - 12*q^2 + 12*q + 6=7*(q-1)^5 + 45*(q-1)^4 + 99*(q-1)^3 + 85*(q-1)^2 + 30*(q-1) + 12 by ring]
    positivity

theorem seed_minor0 (q : ℝ) (hq : 0<q) : (0:ℝ)≤1 := by
  positivity

theorem seed_minor1 (q : ℝ) (hq : 0<q) : 0<(q + 1)*(q + 4) := by
  positivity

theorem seed_minor2 (q : ℝ) (hq : 0<q) : 0<4*(q + 1)^2*(q^3 + q^2 + q + 3) := by
  positivity

theorem seed_minor3 (q : ℝ) (hq : 0<q) : 0≤12*q*(q - 1)^2*(q + 1)^5 := by
  positivity

theorem seed_minor4 (q : ℝ) (hq : 0<q) : 0<(q + 1)*(q^3 + 10*q^2 + 24*q + 14) := by
  positivity

theorem seed_minor5 (q : ℝ) (hq : 0<q) : 0<2*(q + 1)^2*(7*q^5 + 10*q^4 - 11*q^3 - 12*q^2 + 12*q + 6) := by
  have hb := seed_factor q hq
  positivity

theorem seed_minor6 (q : ℝ) (hq : 0<q) : 0≤12*q^3*(q - 1)^2*(q + 1)^5 := by
  positivity

theorem seed_minor7 (q : ℝ) (hq : 0<q) : 0<q^2 + 4*q + 2 := by
  positivity

theorem seed_minor8 (q : ℝ) (hq : 0<q) : 0<2*(q + 1)*(4*q^4 + 16*q^3 + 33*q^2 + 32*q + 6) := by
  positivity

theorem seed_minor9 (q : ℝ) (hq : 0<q) : 0≤12*q*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) := by
  positivity

theorem seed_minor10 (q : ℝ) (hq : 0<q) : 0<(q + 2)*(q^3 + 8*q^2 + 10*q + 2) := by
  positivity

theorem seed_minor11 (q : ℝ) (hq : 0<q) : 0<2*(q + 1)*(14*q^6 + 65*q^5 + 144*q^4 + 202*q^3 + 162*q^2 + 54*q + 6) := by
  positivity

theorem seed_minor12 (q : ℝ) (hq : 0<q) : 0≤12*q^3*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) := by
  positivity

theorem seed_minor13 (q : ℝ) (hq : 0<q) : 0<q^2 + 3*q + 1 := by
  positivity

theorem seed_minor14 (q : ℝ) (hq : 0<q) : 0<6*q*(q + 1)*(2*q^3 + 7*q^2 + 11*q + 7) := by
  positivity

theorem seed_minor15 (q : ℝ) (hq : 0<q) : 0≤108*q^2*(q + 1)^4*(q^2 + q + 1) := by
  positivity

theorem seed_minor16 (q : ℝ) (hq : 0<q) : 0<q*(q^3 + 9*q^2 + 19*q + 12) := by
  positivity

theorem seed_minor17 (q : ℝ) (hq : 0<q) : 0<6*q^2*(q + 1)*(7*q^4 + 29*q^3 + 49*q^2 + 44*q + 18) := by
  positivity

theorem seed_minor18 (q : ℝ) (hq : 0<q) : 0≤108*q^4*(q + 1)^4*(q^2 + q + 1) := by
  positivity

theorem seed_minor19 (q : ℝ) (hq : 0<q) : 0<q*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor20 (q : ℝ) (hq : 0<q) : 0<6*q^3*(q + 1)*(2*q^3 + 7*q^2 + 11*q + 7) := by
  positivity

theorem seed_minor21 (q : ℝ) (hq : 0<q) : 0≤108*q^5*(q + 1)^4*(q^2 + q + 1) := by
  positivity

theorem seed_minor22 (q : ℝ) (hq : 0<q) : 0<q^2*(q^3 + 9*q^2 + 19*q + 12) := by
  positivity

theorem seed_minor23 (q : ℝ) (hq : 0<q) : 0<6*q^4*(q + 1)*(7*q^4 + 29*q^3 + 49*q^2 + 44*q + 18) := by
  positivity

theorem seed_minor24 (q : ℝ) (hq : 0<q) : 0≤108*q^7*(q + 1)^4*(q^2 + q + 1) := by
  positivity

theorem seed_minor25 (q : ℝ) (hq : 0<q) : 0<q*(2*q + 1) := by
  positivity

theorem seed_minor26 (q : ℝ) (hq : 0<q) : 0<2*q^3*(q + 1)*(4*q^3 + 12*q^2 + 17*q + 14) := by
  positivity

theorem seed_minor27 (q : ℝ) (hq : 0<q) : 0≤12*q^5*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) := by
  positivity

theorem seed_minor28 (q : ℝ) (hq : 0<q) : 0<q^2*(2*q^2 + 9*q + 8) := by
  positivity

theorem seed_minor29 (q : ℝ) (hq : 0<q) : 0<2*q^4*(q + 1)*(14*q^4 + 51*q^3 + 70*q^2 + 52*q + 24) := by
  positivity

theorem seed_minor30 (q : ℝ) (hq : 0<q) : 0≤12*q^7*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) := by
  positivity

theorem seed_minor31 (q : ℝ) (hq : 0<q) : 0<q*(q + 1) := by
  positivity

theorem seed_minor32 (q : ℝ) (hq : 0<q) : 0<2*q^3*(q + 1)^2*(q^2 + 4*q + 7) := by
  positivity

theorem seed_minor33 (q : ℝ) (hq : 0<q) : 0≤12*q^5*(q - 1)^2*(q + 1)^5 := by
  positivity

theorem seed_minor34 (q : ℝ) (hq : 0<q) : 0<q^2*(q + 1)*(q + 4) := by
  positivity

theorem seed_minor35 (q : ℝ) (hq : 0<q) : 0<4*q^4*(q + 1)^2*(q^3 + q^2 + q + 3) := by
  positivity

theorem seed_minor36 (q : ℝ) (hq : 0<q) : 0≤12*q^7*(q - 1)^2*(q + 1)^5 := by
  positivity

theorem seed_minor37 (q : ℝ) (hq : 0<q) : 0≤q := by
  positivity

theorem seed_minor38 (q : ℝ) (hq : 0<q) : 0<4*(q + 1)*(q^2 + 3*q + 3) := by
  positivity

theorem seed_minor39 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4 := by
  positivity

theorem seed_minor40 (q : ℝ) (hq : 0<q) : 0<(q + 1)*(q + 4)*(q^2 + 4*q + 2) := by
  positivity

theorem seed_minor41 (q : ℝ) (hq : 0<q) : 0<2*(q + 1)^2*(q^2 + 4*q + 2)*(7*q^3 + 21*q^2 + 24*q + 12) := by
  positivity

theorem seed_minor42 (q : ℝ) (hq : 0<q) : 0≤12*q^3*(q + 1)^5*(q^2 + 4*q + 2) := by
  positivity

theorem seed_minor43 (q : ℝ) (hq : 0<q) : 0<2*(q + 1)*(4*q^2 + 9*q + 7) := by
  positivity

theorem seed_minor44 (q : ℝ) (hq : 0<q) : 0≤12*(q + 1)^4*(4*q^2 + 1) := by
  positivity

theorem seed_minor45 (q : ℝ) (hq : 0<q) : 0<(q + 1)*(q + 4)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor46 (q : ℝ) (hq : 0<q) : 0<4*(q + 1)^2*(q^2 + 3*q + 1)*(7*q^3 + 15*q^2 + 10*q + 3) := by
  positivity

theorem seed_minor47 (q : ℝ) (hq : 0<q) : 0≤12*q*(q + 1)^5*(4*q^2 + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor48 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)*(4*q^2 + 9*q + 7) := by
  positivity

theorem seed_minor49 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4*(4*q^2 + 1) := by
  positivity

theorem seed_minor50 (q : ℝ) (hq : 0<q) : 0<q*(q + 1)*(q + 4)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor51 (q : ℝ) (hq : 0<q) : 0<4*q^2*(q + 1)^2*(q^2 + 3*q + 1)*(7*q^3 + 15*q^2 + 10*q + 3) := by
  positivity

theorem seed_minor52 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^5*(4*q^2 + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor53 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)*(2*q^3 + 7*q^2 + 10*q + 7) := by
  positivity

theorem seed_minor54 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4*(q^4 + 4*q^3 + 3*q^2 + 1) := by
  positivity

theorem seed_minor55 (q : ℝ) (hq : 0<q) : 0<q*(q + 1)*(q + 4)*(2*q + 1) := by
  positivity

theorem seed_minor56 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)^2*(2*q + 1)*(7*q^4 + 23*q^3 + 26*q^2 + 14*q + 6) := by
  positivity

theorem seed_minor57 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^5*(2*q + 1)*(q^4 + 4*q^3 + 3*q^2 + 1) := by
  positivity

theorem seed_minor58 (q : ℝ) (hq : 0<q) : 0<2*q*(q^2 + 4*q + 7) := by
  positivity

theorem seed_minor59 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q - 1)^2*(q + 1)^2 := by
  positivity

theorem seed_minor60 (q : ℝ) (hq : 0<q) : 0<q*(q + 4) := by
  positivity

theorem seed_minor61 (q : ℝ) (hq : 0<q) : 0<4*q^2*(q^3 + q^2 + q + 3) := by
  positivity

theorem seed_minor62 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q - 1)^2*(q + 1)^2 := by
  positivity

theorem seed_minor63 (q : ℝ) (hq : 0<q) : 0<q*(q + 1)*(q^3 + 10*q^2 + 24*q + 14) := by
  positivity

theorem seed_minor64 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)^2*(7*q^5 + 10*q^4 - 11*q^3 - 12*q^2 + 12*q + 6) := by
  have hb := seed_factor q hq
  positivity

theorem seed_minor65 (q : ℝ) (hq : 0<q) : 0≤12*q^6*(q - 1)^2*(q + 1)^5 := by
  positivity

theorem seed_minor66 (q : ℝ) (hq : 0<q) : 0<q*(q + 1)*(q + 4) := by
  positivity

theorem seed_minor67 (q : ℝ) (hq : 0<q) : 0<4*q^2*(q + 1)^2*(q^3 + q^2 + q + 3) := by
  positivity

theorem seed_minor68 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q - 1)^2*(q + 1)^5 := by
  positivity

theorem seed_minor69 (q : ℝ) (hq : 0<q) : 0<2*(q + 1)*(2*q^2 + 3*q + 2) := by
  positivity

theorem seed_minor70 (q : ℝ) (hq : 0<q) : 0≤12*(q + 1)^4*(q^2 + 1) := by
  positivity

theorem seed_minor71 (q : ℝ) (hq : 0<q) : 0<(q^2 + 3*q + 1)*(q^2 + 4*q + 2) := by
  positivity

theorem seed_minor72 (q : ℝ) (hq : 0<q) : 0<2*(q + 1)*(q^2 + 3*q + 1)*(7*q^4 + 17*q^3 + 19*q^2 + 14*q + 6) := by
  positivity

theorem seed_minor73 (q : ℝ) (hq : 0<q) : 0≤12*q*(q + 1)^4*(q + 2)*(q^2 + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor74 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)*(2*q^2 + 3*q + 2) := by
  positivity

theorem seed_minor75 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4*(q^2 + 1) := by
  positivity

theorem seed_minor76 (q : ℝ) (hq : 0<q) : 0<q*(q^2 + 3*q + 1)*(q^2 + 4*q + 2) := by
  positivity

theorem seed_minor77 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)*(q^2 + 3*q + 1)*(7*q^4 + 17*q^3 + 19*q^2 + 14*q + 6) := by
  positivity

theorem seed_minor78 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^4*(q + 2)*(q^2 + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor79 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)^2*(2*q^2 + 3*q + 2) := by
  positivity

theorem seed_minor80 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^6*(q^2 + 1) := by
  positivity

theorem seed_minor81 (q : ℝ) (hq : 0<q) : 0<q*(2*q + 1)*(q^2 + 4*q + 2) := by
  positivity

theorem seed_minor82 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)^2*(2*q + 1)*(7*q^4 + 17*q^3 + 19*q^2 + 14*q + 6) := by
  positivity

theorem seed_minor83 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^6*(q + 2)*(2*q + 1)*(q^2 + 1) := by
  positivity

theorem seed_minor84 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)*(q^3 + 4*q^2 + 7*q + 2) := by
  positivity

theorem seed_minor85 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4*(q^4 + 3*q^2 + 4*q + 1) := by
  positivity

theorem seed_minor86 (q : ℝ) (hq : 0<q) : 0<q*(q + 1)*(q^2 + 4*q + 2) := by
  positivity

theorem seed_minor87 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)^2*(2*q^5 + 6*q^4 + 15*q^3 + 29*q^2 + 26*q + 6) := by
  positivity

theorem seed_minor88 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^5*(q + 2)*(q^4 + 3*q^2 + 4*q + 1) := by
  positivity

theorem seed_minor89 (q : ℝ) (hq : 0<q) : 0<q*(q + 2)*(q^3 + 8*q^2 + 10*q + 2) := by
  positivity

theorem seed_minor90 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)*(14*q^6 + 65*q^5 + 144*q^4 + 202*q^3 + 162*q^2 + 54*q + 6) := by
  positivity

theorem seed_minor91 (q : ℝ) (hq : 0<q) : 0≤12*q^6*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) := by
  positivity

theorem seed_minor92 (q : ℝ) (hq : 0<q) : 0<q*(q^2 + 4*q + 2) := by
  positivity

theorem seed_minor93 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)*(4*q^4 + 16*q^3 + 33*q^2 + 32*q + 6) := by
  positivity

theorem seed_minor94 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) := by
  positivity

theorem seed_minor95 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)*(2*q^2 + 3*q + 2) := by
  positivity

theorem seed_minor96 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^4*(q^2 + 1) := by
  positivity

theorem seed_minor97 (q : ℝ) (hq : 0<q) : 0<q*(2*q + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor98 (q : ℝ) (hq : 0<q) : 0<2*q^3*(q + 1)*(2*q + 1)*(7*q^4 + 18*q^3 + 23*q^2 + 18*q + 7) := by
  positivity

theorem seed_minor99 (q : ℝ) (hq : 0<q) : 0≤12*q^5*(q + 1)^4*(2*q + 1)*(q^2 + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor100 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)*(q^2 + 3*q + 4) := by
  positivity

theorem seed_minor101 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^4*(q^2 + 4) := by
  positivity

theorem seed_minor102 (q : ℝ) (hq : 0<q) : 0<q*(q + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor103 (q : ℝ) (hq : 0<q) : 0<4*q^3*(q + 1)^2*(q^4 + 3*q^3 + 8*q^2 + 12*q + 7) := by
  positivity

theorem seed_minor104 (q : ℝ) (hq : 0<q) : 0≤12*q^5*(q + 1)^5*(q^2 + 4)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor105 (q : ℝ) (hq : 0<q) : 0<(2*q + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor106 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)*(2*q + 1)*(7*q^4 + 18*q^3 + 23*q^2 + 18*q + 7) := by
  positivity

theorem seed_minor107 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4*(2*q + 1)*(q^2 + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor108 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)*(q^2 + 3*q + 4) := by
  positivity

theorem seed_minor109 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4*(q^2 + 4) := by
  positivity

theorem seed_minor110 (q : ℝ) (hq : 0<q) : 0<(q + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor111 (q : ℝ) (hq : 0<q) : 0<4*q*(q + 1)^2*(q^4 + 3*q^3 + 8*q^2 + 12*q + 7) := by
  positivity

theorem seed_minor112 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^5*(q^2 + 4)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor113 (q : ℝ) (hq : 0<q) : 0<4*q*(q + 1) := by
  positivity

theorem seed_minor114 (q : ℝ) (hq : 0<q) : 0<(q + 1)*(2*q + 1) := by
  positivity

theorem seed_minor115 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)^2*(2*q^2 + 7*q + 7) := by
  positivity

theorem seed_minor116 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^5*(2*q^2 + 4*q + 1) := by
  positivity

theorem seed_minor117 (q : ℝ) (hq : 0<q) : 0<q*(2*q^2 + 9*q + 8) := by
  positivity

theorem seed_minor118 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)*(14*q^4 + 51*q^3 + 70*q^2 + 52*q + 24) := by
  positivity

theorem seed_minor119 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) := by
  positivity

theorem seed_minor120 (q : ℝ) (hq : 0<q) : 0<2*q + 1 := by
  positivity

theorem seed_minor121 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)*(4*q^3 + 12*q^2 + 17*q + 14) := by
  positivity

theorem seed_minor122 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) := by
  positivity

theorem seed_minor123 (q : ℝ) (hq : 0<q) : 0<q + 1 := by
  positivity

theorem seed_minor124 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)^2*(q^2 + 4*q + 7) := by
  positivity

theorem seed_minor125 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q - 1)^2*(q + 1)^5 := by
  positivity

theorem seed_ordered_0_0 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed0 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed0 q t)=0 by dsimp [seed0,mulX,det]; ring]
  · rw [show det (seed0 q t) (mulX t (seed0 q t))=(q^2*t^3 + 4*q^2*t^2 + q^2*t + 6*q*t^2 + 6*q*t + t^2 + 4*t + 1)^2*(1) by dsimp [seed0,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

theorem seed_ordered_0_1 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed1 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed1 q t)=(1)^2*(q^2 + 5*q + t*(8*q^2 + 12*q + t*(4*q^3 + 10*q^2 + 10*q + t*(4*q^3 + 12*q^2 + 8*q + t*(4*q^3 + 5*q^2 + q)) + 4) + 4) + 4) by dsimp [seed0,seed1,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q + 1)*(q + 4)) (2*(q + 1)*(2*q + 1)) (q*(q + 1)) (4*(q + 1)*(q^2 + q + 1)) (2*q*(q + 1)*(q + 2)) (q*(q + 1)*(4*q + 1)) t
    · exact seed_minor1 q hq
    · convert_to 0<4*(q + 1)^2*(q^3 + q^2 + q + 3) using 1 <;> first | exact seed_minor2 q hq | ring
    · convert_to 0≤12*q*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor3 q hq | ring
    · ring
  · rw [show det (seed1 q t) (mulX t (seed0 q t))=(t)^2*(q^4 + 11*q^3 + 34*q^2 + 38*q + t*(8*q^4 + 52*q^3 + 92*q^2 + 56*q + t*(18*q^4 + 56*q^3 + 50*q^2 + 14*q + t*(8*q^4 + 12*q^3 + 4*q^2 + t*(q^4 + q^3)) + 2) + 8) + 14) by dsimp [seed0,seed1,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q + 1)*(q^3 + 10*q^2 + 24*q + 14)) (2*(q + 1)*(2*q^3 + 11*q^2 + 12*q + 2)) (q^2*(q + 1)*(q + 4)) (2*(q + 1)*(8*q^3 + 15*q^2 + 6*q + 1)) (2*q^2*(q + 1)*(2*q + 1)) (q^3*(q + 1)) t
    · exact seed_minor4 q hq
    · convert_to 0<2*(q + 1)^2*(7*q^5 + 10*q^4 - 11*q^3 - 12*q^2 + 12*q + 6) using 1 <;> first | exact seed_minor5 q hq | ring
    · convert_to 0≤12*q^3*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor6 q hq | ring
    · ring

theorem seed_ordered_0_2 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed2 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed2 q t)=(1)^2*(q^2 + 4*q + t*(8*q^2 + 12*q + t*(8*q^3 + 26*q^2 + 38*q + t*(8*q^3 + 28*q^2 + 16*q + t*(8*q^3 + 9*q^2 + 2*q)) + 14) + 8) + 2) by dsimp [seed0,seed2,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q^2 + 4*q + 2) (2*(2*q^2 + 3*q + 2)) (q*(q + 2)) (2*(4*q^3 + 12*q^2 + 17*q + 7)) (2*q*(2*q^2 + 7*q + 4)) (q*(8*q^2 + 9*q + 2)) t
    · exact seed_minor7 q hq
    · convert_to 0<2*(q + 1)*(4*q^4 + 16*q^3 + 33*q^2 + 32*q + 6) using 1 <;> first | exact seed_minor8 q hq | ring
    · convert_to 0≤12*q*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) using 1 <;> first | exact seed_minor9 q hq | ring
    · ring
  · rw [show det (seed2 q t) (mulX t (seed0 q t))=(t)^2*(q^4 + 10*q^3 + 26*q^2 + 22*q + t*(8*q^4 + 44*q^3 + 64*q^2 + 28*q + t*(18*q^4 + 52*q^3 + 46*q^2 + 22*q + t*(8*q^4 + 12*q^3 + 8*q^2 + t*(q^4 + 2*q^3)) + 4) + 4) + 4) by dsimp [seed0,seed2,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q + 2)*(q^3 + 8*q^2 + 10*q + 2)) (2*(2*q^4 + 11*q^3 + 16*q^2 + 7*q + 1)) (q^2*(q^2 + 4*q + 2)) (2*(8*q^4 + 22*q^3 + 21*q^2 + 11*q + 2)) (2*q^2*(2*q^2 + 3*q + 2)) (q^3*(q + 2)) t
    · exact seed_minor10 q hq
    · convert_to 0<2*(q + 1)*(14*q^6 + 65*q^5 + 144*q^4 + 202*q^3 + 162*q^2 + 54*q + 6) using 1 <;> first | exact seed_minor11 q hq | ring
    · convert_to 0≤12*q^3*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) using 1 <;> first | exact seed_minor12 q hq | ring
    · ring

theorem seed_ordered_0_3 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed3 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed3 q t)=(1)^2*(q^2 + 3*q + t*(8*q^2 + 12*q + t*(12*q^3 + 36*q^2 + 48*q + t*(12*q^3 + 44*q^2 + 36*q + t*(12*q^3 + 19*q^2 + 9*q + 1) + 8) + 18) + 8) + 1) by dsimp [seed0,seed3,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q^2 + 3*q + 1) (2*(2*q^2 + 3*q + 2)) (q^2 + 3*q + 1) (2*(6*q^3 + 17*q^2 + 21*q + 8)) (2*(3*q + 2)*(q^2 + 3*q + 1)) (12*q^3 + 19*q^2 + 9*q + 1) t
    · exact seed_minor13 q hq
    · convert_to 0<6*q*(q + 1)*(2*q^3 + 7*q^2 + 11*q + 7) using 1 <;> first | exact seed_minor14 q hq | ring
    · convert_to 0≤108*q^2*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor15 q hq | ring
    · ring
  · rw [show det (seed3 q t) (mulX t (seed0 q t))=(t)^2*(q^4 + 9*q^3 + 19*q^2 + 12*q + t*(8*q^4 + 36*q^3 + 44*q^2 + 12*q + t*(18*q^4 + 48*q^3 + 36*q^2 + 12*q + t*(8*q^4 + 12*q^3 + 8*q^2 + t*(q^4 + 3*q^3 + q^2))))) by dsimp [seed0,seed3,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q^3 + 9*q^2 + 19*q + 12)) (2*q*(2*q + 3)*(q^2 + 3*q + 1)) (q^2*(q^2 + 3*q + 1)) (2*q*(8*q^3 + 21*q^2 + 17*q + 6)) (2*q^2*(2*q^2 + 3*q + 2)) (q^2*(q^2 + 3*q + 1)) t
    · exact seed_minor16 q hq
    · convert_to 0<6*q^2*(q + 1)*(7*q^4 + 29*q^3 + 49*q^2 + 44*q + 18) using 1 <;> first | exact seed_minor17 q hq | ring
    · convert_to 0≤108*q^4*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor18 q hq | ring
    · ring

theorem seed_ordered_0_4 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed4 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed4 q t)=(1)^2*(q^3 + 3*q^2 + q + t*(8*q^3 + 12*q^2 + 8*q + t*(12*q^4 + 36*q^3 + 48*q^2 + 18*q + t*(12*q^4 + 44*q^3 + 36*q^2 + 8*q + t*(12*q^4 + 19*q^3 + 9*q^2 + q))))) by dsimp [seed0,seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q^2 + 3*q + 1)) (2*q*(2*q^2 + 3*q + 2)) (q*(q^2 + 3*q + 1)) (2*q*(6*q^3 + 17*q^2 + 21*q + 8)) (2*q*(3*q + 2)*(q^2 + 3*q + 1)) (q*(12*q^3 + 19*q^2 + 9*q + 1)) t
    · exact seed_minor19 q hq
    · convert_to 0<6*q^3*(q + 1)*(2*q^3 + 7*q^2 + 11*q + 7) using 1 <;> first | exact seed_minor20 q hq | ring
    · convert_to 0≤108*q^5*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor21 q hq | ring
    · ring
  · rw [show det (seed4 q t) (mulX t (seed0 q t))=(t)^2*(q^5 + 9*q^4 + 19*q^3 + 12*q^2 + t*(8*q^5 + 36*q^4 + 44*q^3 + 12*q^2 + t*(18*q^5 + 48*q^4 + 36*q^3 + 12*q^2 + t*(8*q^5 + 12*q^4 + 8*q^3 + t*(q^5 + 3*q^4 + q^3))))) by dsimp [seed0,seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q^2*(q^3 + 9*q^2 + 19*q + 12)) (2*q^2*(2*q + 3)*(q^2 + 3*q + 1)) (q^3*(q^2 + 3*q + 1)) (2*q^2*(8*q^3 + 21*q^2 + 17*q + 6)) (2*q^3*(2*q^2 + 3*q + 2)) (q^3*(q^2 + 3*q + 1)) t
    · exact seed_minor22 q hq
    · convert_to 0<6*q^4*(q + 1)*(7*q^4 + 29*q^3 + 49*q^2 + 44*q + 18) using 1 <;> first | exact seed_minor23 q hq | ring
    · convert_to 0≤108*q^7*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor24 q hq | ring
    · ring

theorem seed_ordered_0_5 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed5 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed5 q t)=(1)^2*(2*q^2 + q + t*(8*q^3 + 12*q^2 + 8*q + t*(4*q^5 + 22*q^4 + 46*q^3 + 52*q^2 + 18*q + t*(4*q^5 + 28*q^4 + 64*q^3 + 44*q^2 + 8*q + t*(4*q^5 + 22*q^4 + 26*q^3 + 10*q^2 + q))))) by dsimp [seed0,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(2*q + 1)) (2*q*(2*q^2 + 3*q + 2)) (q*(2*q^2 + 4*q + 1)) (2*q*(2*q^4 + 11*q^3 + 21*q^2 + 22*q + 8)) (2*q*(q^4 + 7*q^3 + 16*q^2 + 11*q + 2)) (q*(2*q + 1)*(2*q^3 + 10*q^2 + 8*q + 1)) t
    · exact seed_minor25 q hq
    · convert_to 0<2*q^3*(q + 1)*(4*q^3 + 12*q^2 + 17*q + 14) using 1 <;> first | exact seed_minor26 q hq | ring
    · convert_to 0≤12*q^5*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) using 1 <;> first | exact seed_minor27 q hq | ring
    · ring
  · rw [show det (seed5 q t) (mulX t (seed0 q t))=(t)^2*(2*q^4 + 9*q^3 + 8*q^2 + t*(16*q^4 + 28*q^3 + 8*q^2 + t*(14*q^5 + 38*q^4 + 26*q^3 + 8*q^2 + t*(8*q^5 + 12*q^4 + 8*q^3 + t*(2*q^5 + 4*q^4 + q^3))))) by dsimp [seed0,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q^2*(2*q^2 + 9*q + 8)) (2*q^2*(4*q^2 + 7*q + 2)) (q^3*(2*q + 1)) (2*q^2*(7*q^3 + 17*q^2 + 12*q + 4)) (2*q^3*(2*q^2 + 3*q + 2)) (q^3*(2*q^2 + 4*q + 1)) t
    · exact seed_minor28 q hq
    · convert_to 0<2*q^4*(q + 1)*(14*q^4 + 51*q^3 + 70*q^2 + 52*q + 24) using 1 <;> first | exact seed_minor29 q hq | ring
    · convert_to 0≤12*q^7*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) using 1 <;> first | exact seed_minor30 q hq | ring
    · ring

theorem seed_ordered_0_6 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed6 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed6 q t)=(1)^2*(q^2 + q + t*(4*q^3 + 12*q^2 + 8*q + t*(2*q^5 + 14*q^4 + 50*q^3 + 56*q^2 + 18*q + t*(8*q^5 + 56*q^4 + 92*q^3 + 52*q^2 + 8*q + t*(14*q^5 + 38*q^4 + 34*q^3 + 11*q^2 + q))))) by dsimp [seed0,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)) (2*q*(q + 1)*(q + 2)) (q*(q + 1)*(4*q + 1)) (2*q*(q + 1)*(q^3 + 6*q^2 + 15*q + 8)) (2*q*(q + 1)*(2*q^3 + 12*q^2 + 11*q + 2)) (q*(q + 1)*(14*q^3 + 24*q^2 + 10*q + 1)) t
    · exact seed_minor31 q hq
    · convert_to 0<2*q^3*(q + 1)^2*(q^2 + 4*q + 7) using 1 <;> first | exact seed_minor32 q hq | ring
    · convert_to 0≤12*q^5*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor33 q hq | ring
    · ring
  · rw [show det (seed6 q t) (mulX t (seed0 q t))=(t)^2*(q^4 + 5*q^3 + 4*q^2 + t*(8*q^4 + 12*q^3 + 4*q^2 + t*(4*q^5 + 10*q^4 + 10*q^3 + 4*q^2 + t*(4*q^5 + 12*q^4 + 8*q^3 + t*(4*q^5 + 5*q^4 + q^3))))) by dsimp [seed0,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q^2*(q + 1)*(q + 4)) (2*q^2*(q + 1)*(2*q + 1)) (q^3*(q + 1)) (4*q^2*(q + 1)*(q^2 + q + 1)) (2*q^3*(q + 1)*(q + 2)) (q^3*(q + 1)*(4*q + 1)) t
    · exact seed_minor34 q hq
    · convert_to 0<4*q^4*(q + 1)^2*(q^3 + q^2 + q + 3) using 1 <;> first | exact seed_minor35 q hq | ring
    · convert_to 0≤12*q^7*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor36 q hq | ring
    · ring

theorem seed_ordered_0_7 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed7 q t)=(q^2*t^3 + 4*q^2*t^2 + q^2*t + 6*q*t^2 + 6*q*t + t^2 + 4*t + 1)^2*(q) by dsimp [seed0,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor37 q hq
  · rw [show det (seed7 q t) (mulX t (seed0 q t))=0 by dsimp [seed0,seed7,mulX,det]; ring]

theorem seed_ordered_1_1 (q t : ℝ) (hq : 0<q) : ordered t (seed1 q t) (seed1 q t) := by
  constructor
  · rw [show det (seed1 q t) (seed1 q t)=0 by dsimp [seed1,mulX,det]; ring]
  · rw [show det (seed1 q t) (mulX t (seed1 q t))=(t*(q + 1)*(q*t^2 + 4*q*t + q + 2*t + 4))^2*(1) by dsimp [seed1,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

theorem seed_ordered_1_2 (q t : ℝ) (hq : 0<q) : ordered t (seed1 q t) (seed2 q t) := by
  constructor
  · rw [show det (seed1 q t) (seed2 q t)=(t)^2*(4*q^3 + 16*q^2 + 24*q + t*(4*q^3 + 16*q^2 + 12*q + t*(4*q^3 + 4*q^2)) + 12) by dsimp [seed1,seed2,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (4*(q + 1)*(q^2 + 3*q + 3)) (2*q*(q + 1)*(q + 3)) (4*q^2*(q + 1)) t
    · exact seed_minor38 q hq
    · convert_to 0≤12*q^2*(q + 1)^4 using 1 <;> first | exact seed_minor39 q hq | ring
    · ring
  · rw [show det (seed2 q t) (mulX t (seed1 q t))=(t)^2*(q^4 + 9*q^3 + 26*q^2 + 26*q + t*(8*q^4 + 44*q^3 + 68*q^2 + 40*q + t*(18*q^4 + 56*q^3 + 64*q^2 + 34*q + t*(8*q^4 + 20*q^3 + 20*q^2 + 8*q + t*(q^4 + 3*q^3 + 2*q^2)) + 8) + 8) + 8) by dsimp [seed1,seed2,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q + 1)*(q + 4)*(q^2 + 4*q + 2)) (2*(q + 1)*(2*q + 1)*(q^2 + 4*q + 2)) (q*(q + 1)*(q^2 + 4*q + 2)) (2*(q + 1)^2*(8*q^2 + 7*q + 4)) (2*q*(q + 1)*(2*q^2 + 3*q + 2)) (q^2*(q + 1)*(q + 2)) t
    · exact seed_minor40 q hq
    · convert_to 0<2*(q + 1)^2*(q^2 + 4*q + 2)*(7*q^3 + 21*q^2 + 24*q + 12) using 1 <;> first | exact seed_minor41 q hq | ring
    · convert_to 0≤12*q^3*(q + 1)^5*(q^2 + 4*q + 2) using 1 <;> first | exact seed_minor42 q hq | ring
    · ring

theorem seed_ordered_1_3 (q t : ℝ) (hq : 0<q) : ordered t (seed1 q t) (seed3 q t) := by
  constructor
  · rw [show det (seed1 q t) (seed3 q t)=(t)^2*(8*q^3 + 26*q^2 + 32*q + t*(8*q^3 + 32*q^2 + 32*q + t*(8*q^3 + 14*q^2 + 8*q + 2) + 8) + 14) by dsimp [seed1,seed3,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*(q + 1)*(4*q^2 + 9*q + 7)) (4*(q + 1)*(q^2 + 3*q + 1)) (2*(q + 1)*(4*q^2 + 3*q + 1)) t
    · exact seed_minor43 q hq
    · convert_to 0≤12*(q + 1)^4*(4*q^2 + 1) using 1 <;> first | exact seed_minor44 q hq | ring
    · ring
  · rw [show det (seed3 q t) (mulX t (seed1 q t))=(t)^2*(q^4 + 8*q^3 + 20*q^2 + 17*q + t*(8*q^4 + 36*q^3 + 48*q^2 + 24*q + t*(18*q^4 + 52*q^3 + 52*q^2 + 22*q + t*(8*q^4 + 20*q^3 + 20*q^2 + 8*q + t*(q^4 + 4*q^3 + 4*q^2 + q)) + 4) + 4) + 4) by dsimp [seed1,seed3,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q + 1)*(q + 4)*(q^2 + 3*q + 1)) (2*(q + 1)*(2*q + 1)*(q^2 + 3*q + 1)) (q*(q + 1)*(q^2 + 3*q + 1)) (4*(q + 1)^2*(4*q^2 + 3*q + 1)) (2*q*(q + 1)*(2*q^2 + 3*q + 2)) (q*(q + 1)*(q^2 + 3*q + 1)) t
    · exact seed_minor45 q hq
    · convert_to 0<4*(q + 1)^2*(q^2 + 3*q + 1)*(7*q^3 + 15*q^2 + 10*q + 3) using 1 <;> first | exact seed_minor46 q hq | ring
    · convert_to 0≤12*q*(q + 1)^5*(4*q^2 + 1)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor47 q hq | ring
    · ring

theorem seed_ordered_1_4 (q t : ℝ) (hq : 0<q) : ordered t (seed1 q t) (seed4 q t) := by
  constructor
  · rw [show det (seed1 q t) (seed4 q t)=(t)^2*(8*q^4 + 26*q^3 + 32*q^2 + 14*q + t*(8*q^4 + 32*q^3 + 32*q^2 + 8*q + t*(8*q^4 + 14*q^3 + 8*q^2 + 2*q))) by dsimp [seed1,seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q + 1)*(4*q^2 + 9*q + 7)) (4*q*(q + 1)*(q^2 + 3*q + 1)) (2*q*(q + 1)*(4*q^2 + 3*q + 1)) t
    · exact seed_minor48 q hq
    · convert_to 0≤12*q^2*(q + 1)^4*(4*q^2 + 1) using 1 <;> first | exact seed_minor49 q hq | ring
    · ring
  · rw [show det (seed4 q t) (mulX t (seed1 q t))=(t)^2*(q^5 + 8*q^4 + 20*q^3 + 17*q^2 + 4*q + t*(8*q^5 + 36*q^4 + 48*q^3 + 24*q^2 + 4*q + t*(18*q^5 + 52*q^4 + 52*q^3 + 22*q^2 + 4*q + t*(8*q^5 + 20*q^4 + 20*q^3 + 8*q^2 + t*(q^5 + 4*q^4 + 4*q^3 + q^2))))) by dsimp [seed1,seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)*(q + 4)*(q^2 + 3*q + 1)) (2*q*(q + 1)*(2*q + 1)*(q^2 + 3*q + 1)) (q^2*(q + 1)*(q^2 + 3*q + 1)) (4*q*(q + 1)^2*(4*q^2 + 3*q + 1)) (2*q^2*(q + 1)*(2*q^2 + 3*q + 2)) (q^2*(q + 1)*(q^2 + 3*q + 1)) t
    · exact seed_minor50 q hq
    · convert_to 0<4*q^2*(q + 1)^2*(q^2 + 3*q + 1)*(7*q^3 + 15*q^2 + 10*q + 3) using 1 <;> first | exact seed_minor51 q hq | ring
    · convert_to 0≤12*q^4*(q + 1)^5*(4*q^2 + 1)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor52 q hq | ring
    · ring

theorem seed_ordered_1_5 (q t : ℝ) (hq : 0<q) : ordered t (seed1 q t) (seed5 q t) := by
  constructor
  · rw [show det (seed1 q t) (seed5 q t)=(t)^2*(4*q^5 + 18*q^4 + 34*q^3 + 34*q^2 + 14*q + t*(4*q^5 + 24*q^4 + 52*q^3 + 40*q^2 + 8*q + t*(4*q^5 + 18*q^4 + 22*q^3 + 10*q^2 + 2*q))) by dsimp [seed1,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q + 1)*(2*q^3 + 7*q^2 + 10*q + 7)) (2*q*(q + 1)*(q^3 + 5*q^2 + 8*q + 2)) (2*q*(q + 1)*(2*q^3 + 7*q^2 + 4*q + 1)) t
    · exact seed_minor53 q hq
    · convert_to 0≤12*q^2*(q + 1)^4*(q^4 + 4*q^3 + 3*q^2 + 1) using 1 <;> first | exact seed_minor54 q hq | ring
    · ring
  · rw [show det (seed5 q t) (mulX t (seed1 q t))=(t)^2*(2*q^4 + 11*q^3 + 13*q^2 + 4*q + t*(16*q^4 + 32*q^3 + 20*q^2 + 4*q + t*(14*q^5 + 40*q^4 + 40*q^3 + 18*q^2 + 4*q + t*(8*q^5 + 20*q^4 + 20*q^3 + 8*q^2 + t*(2*q^5 + 6*q^4 + 5*q^3 + q^2))))) by dsimp [seed1,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)*(q + 4)*(2*q + 1)) (2*q*(q + 1)*(2*q + 1)^2) (q^2*(q + 1)*(2*q + 1)) (2*q*(q + 1)^2*(7*q^2 + 4*q + 2)) (2*q^2*(q + 1)*(2*q^2 + 3*q + 2)) (q^2*(q + 1)*(2*q^2 + 4*q + 1)) t
    · exact seed_minor55 q hq
    · convert_to 0<2*q^2*(q + 1)^2*(2*q + 1)*(7*q^4 + 23*q^3 + 26*q^2 + 14*q + 6) using 1 <;> first | exact seed_minor56 q hq | ring
    · convert_to 0≤12*q^4*(q + 1)^5*(2*q + 1)*(q^4 + 4*q^3 + 3*q^2 + 1) using 1 <;> first | exact seed_minor57 q hq | ring
    · ring

theorem seed_ordered_1_6 (q t : ℝ) (hq : 0<q) : ordered t (seed1 q t) (seed6 q t) := by
  constructor
  · rw [show det (seed1 q t) (seed6 q t)=(t*(q + 1))^2*(2*q^3 + 8*q^2 + 14*q + t*(8*q^3 + 32*q^2 + 8*q + t*(14*q^3 + 8*q^2 + 2*q))) by dsimp [seed1,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q^2 + 4*q + 7)) (4*q*(q^2 + 4*q + 1)) (2*q*(7*q^2 + 4*q + 1)) t
    · exact seed_minor58 q hq
    · convert_to 0≤12*q^2*(q - 1)^2*(q + 1)^2 using 1 <;> first | exact seed_minor59 q hq | ring
    · ring
  · rw [show det (seed6 q t) (mulX t (seed1 q t))=(t*(q + 1))^2*(q^2 + 4*q + t*(8*q^2 + 4*q + t*(4*q^3 + 6*q^2 + 4*q + t*(4*q^3 + 8*q^2 + t*(4*q^3 + q^2))))) by dsimp [seed1,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 4)) (2*q*(2*q + 1)) (q^2) (4*q*(q^2 + q + 1)) (2*q^2*(q + 2)) (q^2*(4*q + 1)) t
    · exact seed_minor60 q hq
    · convert_to 0<4*q^2*(q^3 + q^2 + q + 3) using 1 <;> first | exact seed_minor61 q hq | ring
    · convert_to 0≤12*q^4*(q - 1)^2*(q + 1)^2 using 1 <;> first | exact seed_minor62 q hq | ring
    · ring

theorem seed_ordered_1_7 (q t : ℝ) (hq : 0<q) : ordered t (seed1 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed1 q t) (seed7 q t)=(t)^2*(q^5 + 11*q^4 + 34*q^3 + 38*q^2 + 14*q + t*(8*q^5 + 52*q^4 + 92*q^3 + 56*q^2 + 8*q + t*(18*q^5 + 56*q^4 + 50*q^3 + 14*q^2 + 2*q + t*(8*q^5 + 12*q^4 + 4*q^3 + t*(q^5 + q^4))))) by dsimp [seed1,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)*(q^3 + 10*q^2 + 24*q + 14)) (2*q*(q + 1)*(2*q^3 + 11*q^2 + 12*q + 2)) (q^3*(q + 1)*(q + 4)) (2*q*(q + 1)*(8*q^3 + 15*q^2 + 6*q + 1)) (2*q^3*(q + 1)*(2*q + 1)) (q^4*(q + 1)) t
    · exact seed_minor63 q hq
    · convert_to 0<2*q^2*(q + 1)^2*(7*q^5 + 10*q^4 - 11*q^3 - 12*q^2 + 12*q + 6) using 1 <;> first | exact seed_minor64 q hq | ring
    · convert_to 0≤12*q^6*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor65 q hq | ring
    · ring
  · rw [show det (seed7 q t) (mulX t (seed1 q t))=(t)^2*(q^3 + 5*q^2 + 4*q + t*(8*q^3 + 12*q^2 + 4*q + t*(4*q^4 + 10*q^3 + 10*q^2 + 4*q + t*(4*q^4 + 12*q^3 + 8*q^2 + t*(4*q^4 + 5*q^3 + q^2))))) by dsimp [seed1,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)*(q + 4)) (2*q*(q + 1)*(2*q + 1)) (q^2*(q + 1)) (4*q*(q + 1)*(q^2 + q + 1)) (2*q^2*(q + 1)*(q + 2)) (q^2*(q + 1)*(4*q + 1)) t
    · exact seed_minor66 q hq
    · convert_to 0<4*q^2*(q + 1)^2*(q^3 + q^2 + q + 3) using 1 <;> first | exact seed_minor67 q hq | ring
    · convert_to 0≤12*q^4*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor68 q hq | ring
    · ring

theorem seed_ordered_2_2 (q t : ℝ) (hq : 0<q) : ordered t (seed2 q t) (seed2 q t) := by
  constructor
  · rw [show det (seed2 q t) (seed2 q t)=0 by dsimp [seed2,mulX,det]; ring]
  · rw [show det (seed2 q t) (mulX t (seed2 q t))=(t*(q^2*t^2 + 4*q^2*t + q^2 + 2*q*t^2 + 6*q*t + 4*q + 4*t + 2))^2*(1) by dsimp [seed2,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

theorem seed_ordered_2_3 (q t : ℝ) (hq : 0<q) : ordered t (seed2 q t) (seed3 q t) := by
  constructor
  · rw [show det (seed2 q t) (seed3 q t)=(t)^2*(4*q^3 + 10*q^2 + 10*q + t*(4*q^3 + 16*q^2 + 16*q + t*(4*q^3 + 10*q^2 + 10*q + 4) + 4) + 4) by dsimp [seed2,seed3,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*(q + 1)*(2*q^2 + 3*q + 2)) (2*(q + 1)*(q^2 + 3*q + 1)) (2*(q + 1)*(2*q^2 + 3*q + 2)) t
    · exact seed_minor69 q hq
    · convert_to 0≤12*(q + 1)^4*(q^2 + 1) using 1 <;> first | exact seed_minor70 q hq | ring
    · ring
  · rw [show det (seed3 q t) (mulX t (seed2 q t))=(t)^2*(q^4 + 7*q^3 + 15*q^2 + 10*q + t*(8*q^4 + 36*q^3 + 52*q^2 + 36*q + t*(18*q^4 + 56*q^3 + 74*q^2 + 44*q + t*(8*q^4 + 28*q^3 + 32*q^2 + 16*q + t*(q^4 + 5*q^3 + 7*q^2 + 2*q)) + 14) + 8) + 2) by dsimp [seed2,seed3,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q^2 + 3*q + 1)*(q^2 + 4*q + 2)) (2*(q^2 + 3*q + 1)*(2*q^2 + 3*q + 2)) (q*(q + 2)*(q^2 + 3*q + 1)) (2*(8*q^4 + 23*q^3 + 30*q^2 + 20*q + 7)) (2*q*(q + 2)*(2*q^2 + 3*q + 2)) (q*(q + 2)*(q^2 + 3*q + 1)) t
    · exact seed_minor71 q hq
    · convert_to 0<2*(q + 1)*(q^2 + 3*q + 1)*(7*q^4 + 17*q^3 + 19*q^2 + 14*q + 6) using 1 <;> first | exact seed_minor72 q hq | ring
    · convert_to 0≤12*q*(q + 1)^4*(q + 2)*(q^2 + 1)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor73 q hq | ring
    · ring

theorem seed_ordered_2_4 (q t : ℝ) (hq : 0<q) : ordered t (seed2 q t) (seed4 q t) := by
  constructor
  · rw [show det (seed2 q t) (seed4 q t)=(t)^2*(4*q^4 + 10*q^3 + 10*q^2 + 4*q + t*(4*q^4 + 16*q^3 + 16*q^2 + 4*q + t*(4*q^4 + 10*q^3 + 10*q^2 + 4*q))) by dsimp [seed2,seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q + 1)*(2*q^2 + 3*q + 2)) (2*q*(q + 1)*(q^2 + 3*q + 1)) (2*q*(q + 1)*(2*q^2 + 3*q + 2)) t
    · exact seed_minor74 q hq
    · convert_to 0≤12*q^2*(q + 1)^4*(q^2 + 1) using 1 <;> first | exact seed_minor75 q hq | ring
    · ring
  · rw [show det (seed4 q t) (mulX t (seed2 q t))=(t)^2*(q^5 + 7*q^4 + 15*q^3 + 10*q^2 + 2*q + t*(8*q^5 + 36*q^4 + 52*q^3 + 36*q^2 + 8*q + t*(18*q^5 + 56*q^4 + 74*q^3 + 44*q^2 + 14*q + t*(8*q^5 + 28*q^4 + 32*q^3 + 16*q^2 + t*(q^5 + 5*q^4 + 7*q^3 + 2*q^2))))) by dsimp [seed2,seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q^2 + 3*q + 1)*(q^2 + 4*q + 2)) (2*q*(q^2 + 3*q + 1)*(2*q^2 + 3*q + 2)) (q^2*(q + 2)*(q^2 + 3*q + 1)) (2*q*(8*q^4 + 23*q^3 + 30*q^2 + 20*q + 7)) (2*q^2*(q + 2)*(2*q^2 + 3*q + 2)) (q^2*(q + 2)*(q^2 + 3*q + 1)) t
    · exact seed_minor76 q hq
    · convert_to 0<2*q^2*(q + 1)*(q^2 + 3*q + 1)*(7*q^4 + 17*q^3 + 19*q^2 + 14*q + 6) using 1 <;> first | exact seed_minor77 q hq | ring
    · convert_to 0≤12*q^4*(q + 1)^4*(q + 2)*(q^2 + 1)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor78 q hq | ring
    · ring

theorem seed_ordered_2_5 (q t : ℝ) (hq : 0<q) : ordered t (seed2 q t) (seed5 q t) := by
  constructor
  · rw [show det (seed2 q t) (seed5 q t)=(t)^2*(4*q^5 + 14*q^4 + 20*q^3 + 14*q^2 + 4*q + t*(4*q^5 + 20*q^4 + 32*q^3 + 20*q^2 + 4*q + t*(4*q^5 + 14*q^4 + 20*q^3 + 14*q^2 + 4*q))) by dsimp [seed2,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q + 1)^2*(2*q^2 + 3*q + 2)) (2*q*(q + 1)^2*(q^2 + 3*q + 1)) (2*q*(q + 1)^2*(2*q^2 + 3*q + 2)) t
    · exact seed_minor79 q hq
    · convert_to 0≤12*q^2*(q + 1)^6*(q^2 + 1) using 1 <;> first | exact seed_minor80 q hq | ring
    · ring
  · rw [show det (seed5 q t) (mulX t (seed2 q t))=(t)^2*(2*q^4 + 9*q^3 + 8*q^2 + 2*q + t*(16*q^4 + 32*q^3 + 28*q^2 + 8*q + t*(14*q^5 + 42*q^4 + 62*q^3 + 42*q^2 + 14*q + t*(8*q^5 + 28*q^4 + 32*q^3 + 16*q^2 + t*(2*q^5 + 8*q^4 + 9*q^3 + 2*q^2))))) by dsimp [seed2,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(2*q + 1)*(q^2 + 4*q + 2)) (2*q*(2*q + 1)*(2*q^2 + 3*q + 2)) (q^2*(q + 2)*(2*q + 1)) (2*q*(q^2 + q + 1)*(7*q^2 + 12*q + 7)) (2*q^2*(q + 2)*(2*q^2 + 3*q + 2)) (q^2*(q + 2)*(2*q^2 + 4*q + 1)) t
    · exact seed_minor81 q hq
    · convert_to 0<2*q^2*(q + 1)^2*(2*q + 1)*(7*q^4 + 17*q^3 + 19*q^2 + 14*q + 6) using 1 <;> first | exact seed_minor82 q hq | ring
    · convert_to 0≤12*q^4*(q + 1)^6*(q + 2)*(2*q + 1)*(q^2 + 1) using 1 <;> first | exact seed_minor83 q hq | ring
    · ring

theorem seed_ordered_2_6 (q t : ℝ) (hq : 0<q) : ordered t (seed2 q t) (seed6 q t) := by
  constructor
  · rw [show det (seed2 q t) (seed6 q t)=(t)^2*(2*q^5 + 10*q^4 + 22*q^3 + 18*q^2 + 4*q + t*(8*q^5 + 40*q^4 + 52*q^3 + 24*q^2 + 4*q + t*(14*q^5 + 34*q^4 + 34*q^3 + 18*q^2 + 4*q))) by dsimp [seed2,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q + 1)*(q^3 + 4*q^2 + 7*q + 2)) (2*q*(q + 1)*(2*q^3 + 8*q^2 + 5*q + 1)) (2*q*(q + 1)*(7*q^3 + 10*q^2 + 7*q + 2)) t
    · exact seed_minor84 q hq
    · convert_to 0≤12*q^2*(q + 1)^4*(q^4 + 3*q^2 + 4*q + 1) using 1 <;> first | exact seed_minor85 q hq | ring
    · ring
  · rw [show det (seed6 q t) (mulX t (seed2 q t))=(t)^2*(q^4 + 5*q^3 + 6*q^2 + 2*q + t*(8*q^4 + 20*q^3 + 20*q^2 + 8*q + t*(4*q^5 + 18*q^4 + 40*q^3 + 40*q^2 + 14*q + t*(4*q^5 + 20*q^4 + 32*q^3 + 16*q^2 + t*(4*q^5 + 13*q^4 + 11*q^3 + 2*q^2))))) by dsimp [seed2,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)*(q^2 + 4*q + 2)) (2*q*(q + 1)*(2*q^2 + 3*q + 2)) (q^2*(q + 1)*(q + 2)) (2*q*(q + 1)^2*(2*q^2 + 4*q + 7)) (2*q^2*(q + 1)*(q + 2)^2) (q^2*(q + 1)*(q + 2)*(4*q + 1)) t
    · exact seed_minor86 q hq
    · convert_to 0<2*q^2*(q + 1)^2*(2*q^5 + 6*q^4 + 15*q^3 + 29*q^2 + 26*q + 6) using 1 <;> first | exact seed_minor87 q hq | ring
    · convert_to 0≤12*q^4*(q + 1)^5*(q + 2)*(q^4 + 3*q^2 + 4*q + 1) using 1 <;> first | exact seed_minor88 q hq | ring
    · ring

theorem seed_ordered_2_7 (q t : ℝ) (hq : 0<q) : ordered t (seed2 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed2 q t) (seed7 q t)=(t)^2*(q^5 + 10*q^4 + 26*q^3 + 22*q^2 + 4*q + t*(8*q^5 + 44*q^4 + 64*q^3 + 28*q^2 + 4*q + t*(18*q^5 + 52*q^4 + 46*q^3 + 22*q^2 + 4*q + t*(8*q^5 + 12*q^4 + 8*q^3 + t*(q^5 + 2*q^4))))) by dsimp [seed2,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 2)*(q^3 + 8*q^2 + 10*q + 2)) (2*q*(2*q^4 + 11*q^3 + 16*q^2 + 7*q + 1)) (q^3*(q^2 + 4*q + 2)) (2*q*(8*q^4 + 22*q^3 + 21*q^2 + 11*q + 2)) (2*q^3*(2*q^2 + 3*q + 2)) (q^4*(q + 2)) t
    · exact seed_minor89 q hq
    · convert_to 0<2*q^2*(q + 1)*(14*q^6 + 65*q^5 + 144*q^4 + 202*q^3 + 162*q^2 + 54*q + 6) using 1 <;> first | exact seed_minor90 q hq | ring
    · convert_to 0≤12*q^6*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) using 1 <;> first | exact seed_minor91 q hq | ring
    · ring
  · rw [show det (seed7 q t) (mulX t (seed2 q t))=(t)^2*(q^3 + 4*q^2 + 2*q + t*(8*q^3 + 12*q^2 + 8*q + t*(8*q^4 + 26*q^3 + 38*q^2 + 14*q + t*(8*q^4 + 28*q^3 + 16*q^2 + t*(8*q^4 + 9*q^3 + 2*q^2))))) by dsimp [seed2,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q^2 + 4*q + 2)) (2*q*(2*q^2 + 3*q + 2)) (q^2*(q + 2)) (2*q*(4*q^3 + 12*q^2 + 17*q + 7)) (2*q^2*(2*q^2 + 7*q + 4)) (q^2*(8*q^2 + 9*q + 2)) t
    · exact seed_minor92 q hq
    · convert_to 0<2*q^2*(q + 1)*(4*q^4 + 16*q^3 + 33*q^2 + 32*q + 6) using 1 <;> first | exact seed_minor93 q hq | ring
    · convert_to 0≤12*q^4*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) using 1 <;> first | exact seed_minor94 q hq | ring
    · ring

theorem seed_ordered_3_3 (q t : ℝ) (hq : 0<q) : ordered t (seed3 q t) (seed3 q t) := by
  constructor
  · rw [show det (seed3 q t) (seed3 q t)=0 by dsimp [seed3,mulX,det]; ring]
  · rw [show det (seed3 q t) (mulX t (seed3 q t))=(t*(q^2*t^2 + 4*q^2*t + q^2 + 3*q*t^2 + 6*q*t + 3*q + t^2 + 4*t + 1))^2*(1) by dsimp [seed3,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

theorem seed_ordered_3_4 (q t : ℝ) (hq : 0<q) : ordered t (seed3 q t) (seed4 q t) := by
  constructor
  · rw [show det (seed3 q t) (seed4 q t)=0 by dsimp [seed3,seed4,mulX,det]; ring]
  · rw [show det (seed4 q t) (mulX t (seed3 q t))=(t*(q^2*t^2 + 4*q^2*t + q^2 + 3*q*t^2 + 6*q*t + 3*q + t^2 + 4*t + 1))^2*(q) by dsimp [seed3,seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor37 q hq

theorem seed_ordered_3_5 (q t : ℝ) (hq : 0<q) : ordered t (seed3 q t) (seed5 q t) := by
  constructor
  · rw [show det (seed3 q t) (seed5 q t)=(t)^2*(4*q^5 + 10*q^4 + 10*q^3 + 4*q^2 + t*(4*q^5 + 16*q^4 + 16*q^3 + 4*q^2 + t*(4*q^5 + 10*q^4 + 10*q^3 + 4*q^2))) by dsimp [seed3,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q^2*(q + 1)*(2*q^2 + 3*q + 2)) (2*q^2*(q + 1)*(q^2 + 3*q + 1)) (2*q^2*(q + 1)*(2*q^2 + 3*q + 2)) t
    · exact seed_minor95 q hq
    · convert_to 0≤12*q^4*(q + 1)^4*(q^2 + 1) using 1 <;> first | exact seed_minor96 q hq | ring
    · ring
  · rw [show det (seed5 q t) (mulX t (seed3 q t))=(t)^2*(2*q^4 + 7*q^3 + 5*q^2 + q + t*(16*q^4 + 32*q^3 + 28*q^2 + 8*q + t*(14*q^5 + 44*q^4 + 74*q^3 + 56*q^2 + 18*q + t*(8*q^5 + 36*q^4 + 52*q^3 + 36*q^2 + 8*q + t*(2*q^5 + 10*q^4 + 15*q^3 + 7*q^2 + q))))) by dsimp [seed3,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(2*q + 1)*(q^2 + 3*q + 1)) (2*q*(2*q + 1)*(2*q^2 + 3*q + 2)) (q*(2*q + 1)*(q^2 + 3*q + 1)) (2*q*(7*q^4 + 20*q^3 + 30*q^2 + 23*q + 8)) (2*q*(q^2 + 3*q + 1)*(2*q^2 + 3*q + 2)) (q*(q^2 + 3*q + 1)*(2*q^2 + 4*q + 1)) t
    · exact seed_minor97 q hq
    · convert_to 0<2*q^3*(q + 1)*(2*q + 1)*(7*q^4 + 18*q^3 + 23*q^2 + 18*q + 7) using 1 <;> first | exact seed_minor98 q hq | ring
    · convert_to 0≤12*q^5*(q + 1)^4*(2*q + 1)*(q^2 + 1)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor99 q hq | ring
    · ring

theorem seed_ordered_3_6 (q t : ℝ) (hq : 0<q) : ordered t (seed3 q t) (seed6 q t) := by
  constructor
  · rw [show det (seed3 q t) (seed6 q t)=(t)^2*(2*q^5 + 8*q^4 + 14*q^3 + 8*q^2 + t*(8*q^5 + 32*q^4 + 32*q^3 + 8*q^2 + t*(14*q^5 + 32*q^4 + 26*q^3 + 8*q^2))) by dsimp [seed3,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q^2*(q + 1)*(q^2 + 3*q + 4)) (4*q^2*(q + 1)*(q^2 + 3*q + 1)) (2*q^2*(q + 1)*(7*q^2 + 9*q + 4)) t
    · exact seed_minor100 q hq
    · convert_to 0≤12*q^4*(q + 1)^4*(q^2 + 4) using 1 <;> first | exact seed_minor101 q hq | ring
    · ring
  · rw [show det (seed6 q t) (mulX t (seed3 q t))=(t)^2*(q^4 + 4*q^3 + 4*q^2 + q + t*(8*q^4 + 20*q^3 + 20*q^2 + 8*q + t*(4*q^5 + 22*q^4 + 52*q^3 + 52*q^2 + 18*q + t*(4*q^5 + 24*q^4 + 48*q^3 + 36*q^2 + 8*q + t*(4*q^5 + 17*q^4 + 20*q^3 + 8*q^2 + q))))) by dsimp [seed3,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)*(q^2 + 3*q + 1)) (2*q*(q + 1)*(2*q^2 + 3*q + 2)) (q*(q + 1)*(q^2 + 3*q + 1)) (4*q*(q + 1)^2*(q^2 + 3*q + 4)) (2*q*(q + 1)*(q + 2)*(q^2 + 3*q + 1)) (q*(q + 1)*(4*q + 1)*(q^2 + 3*q + 1)) t
    · exact seed_minor102 q hq
    · convert_to 0<4*q^3*(q + 1)^2*(q^4 + 3*q^3 + 8*q^2 + 12*q + 7) using 1 <;> first | exact seed_minor103 q hq | ring
    · convert_to 0≤12*q^5*(q + 1)^5*(q^2 + 4)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor104 q hq | ring
    · ring

theorem seed_ordered_3_7 (q t : ℝ) (hq : 0<q) : ordered t (seed3 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed3 q t) (seed7 q t)=(t)^2*(q^5 + 9*q^4 + 19*q^3 + 12*q^2 + t*(8*q^5 + 36*q^4 + 44*q^3 + 12*q^2 + t*(18*q^5 + 48*q^4 + 36*q^3 + 12*q^2 + t*(8*q^5 + 12*q^4 + 8*q^3 + t*(q^5 + 3*q^4 + q^3))))) by dsimp [seed3,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q^2*(q^3 + 9*q^2 + 19*q + 12)) (2*q^2*(2*q + 3)*(q^2 + 3*q + 1)) (q^3*(q^2 + 3*q + 1)) (2*q^2*(8*q^3 + 21*q^2 + 17*q + 6)) (2*q^3*(2*q^2 + 3*q + 2)) (q^3*(q^2 + 3*q + 1)) t
    · exact seed_minor22 q hq
    · convert_to 0<6*q^4*(q + 1)*(7*q^4 + 29*q^3 + 49*q^2 + 44*q + 18) using 1 <;> first | exact seed_minor23 q hq | ring
    · convert_to 0≤108*q^7*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor24 q hq | ring
    · ring
  · rw [show det (seed7 q t) (mulX t (seed3 q t))=(t)^2*(q^3 + 3*q^2 + q + t*(8*q^3 + 12*q^2 + 8*q + t*(12*q^4 + 36*q^3 + 48*q^2 + 18*q + t*(12*q^4 + 44*q^3 + 36*q^2 + 8*q + t*(12*q^4 + 19*q^3 + 9*q^2 + q))))) by dsimp [seed3,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q^2 + 3*q + 1)) (2*q*(2*q^2 + 3*q + 2)) (q*(q^2 + 3*q + 1)) (2*q*(6*q^3 + 17*q^2 + 21*q + 8)) (2*q*(3*q + 2)*(q^2 + 3*q + 1)) (q*(12*q^3 + 19*q^2 + 9*q + 1)) t
    · exact seed_minor19 q hq
    · convert_to 0<6*q^3*(q + 1)*(2*q^3 + 7*q^2 + 11*q + 7) using 1 <;> first | exact seed_minor20 q hq | ring
    · convert_to 0≤108*q^5*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor21 q hq | ring
    · ring

theorem seed_ordered_4_4 (q t : ℝ) (hq : 0<q) : ordered t (seed4 q t) (seed4 q t) := by
  constructor
  · rw [show det (seed4 q t) (seed4 q t)=0 by dsimp [seed4,mulX,det]; ring]
  · rw [show det (seed4 q t) (mulX t (seed4 q t))=(q*t*(q^2*t^2 + 4*q^2*t + q^2 + 3*q*t^2 + 6*q*t + 3*q + t^2 + 4*t + 1))^2*(1) by dsimp [seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

theorem seed_ordered_4_5 (q t : ℝ) (hq : 0<q) : ordered t (seed4 q t) (seed5 q t) := by
  constructor
  · rw [show det (seed4 q t) (seed5 q t)=(q*t)^2*(4*q^4 + 10*q^3 + 10*q^2 + 4*q + t*(4*q^4 + 16*q^3 + 16*q^2 + 4*q + t*(4*q^4 + 10*q^3 + 10*q^2 + 4*q))) by dsimp [seed4,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q + 1)*(2*q^2 + 3*q + 2)) (2*q*(q + 1)*(q^2 + 3*q + 1)) (2*q*(q + 1)*(2*q^2 + 3*q + 2)) t
    · exact seed_minor74 q hq
    · convert_to 0≤12*q^2*(q + 1)^4*(q^2 + 1) using 1 <;> first | exact seed_minor75 q hq | ring
    · ring
  · rw [show det (seed5 q t) (mulX t (seed4 q t))=(q*t)^2*(2*q^3 + 7*q^2 + 5*q + t*(16*q^3 + 32*q^2 + 28*q + t*(14*q^4 + 44*q^3 + 74*q^2 + 56*q + t*(8*q^4 + 36*q^3 + 52*q^2 + 36*q + t*(2*q^4 + 10*q^3 + 15*q^2 + 7*q + 1) + 8) + 18) + 8) + 1) by dsimp [seed4,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((2*q + 1)*(q^2 + 3*q + 1)) (2*(2*q + 1)*(2*q^2 + 3*q + 2)) ((2*q + 1)*(q^2 + 3*q + 1)) (2*(7*q^4 + 20*q^3 + 30*q^2 + 23*q + 8)) (2*(q^2 + 3*q + 1)*(2*q^2 + 3*q + 2)) ((q^2 + 3*q + 1)*(2*q^2 + 4*q + 1)) t
    · exact seed_minor105 q hq
    · convert_to 0<2*q*(q + 1)*(2*q + 1)*(7*q^4 + 18*q^3 + 23*q^2 + 18*q + 7) using 1 <;> first | exact seed_minor106 q hq | ring
    · convert_to 0≤12*q^2*(q + 1)^4*(2*q + 1)*(q^2 + 1)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor107 q hq | ring
    · ring

theorem seed_ordered_4_6 (q t : ℝ) (hq : 0<q) : ordered t (seed4 q t) (seed6 q t) := by
  constructor
  · rw [show det (seed4 q t) (seed6 q t)=(q*t)^2*(2*q^4 + 8*q^3 + 14*q^2 + 8*q + t*(8*q^4 + 32*q^3 + 32*q^2 + 8*q + t*(14*q^4 + 32*q^3 + 26*q^2 + 8*q))) by dsimp [seed4,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q + 1)*(q^2 + 3*q + 4)) (4*q*(q + 1)*(q^2 + 3*q + 1)) (2*q*(q + 1)*(7*q^2 + 9*q + 4)) t
    · exact seed_minor108 q hq
    · convert_to 0≤12*q^2*(q + 1)^4*(q^2 + 4) using 1 <;> first | exact seed_minor109 q hq | ring
    · ring
  · rw [show det (seed6 q t) (mulX t (seed4 q t))=(q*t)^2*(q^3 + 4*q^2 + 4*q + t*(8*q^3 + 20*q^2 + 20*q + t*(4*q^4 + 22*q^3 + 52*q^2 + 52*q + t*(4*q^4 + 24*q^3 + 48*q^2 + 36*q + t*(4*q^4 + 17*q^3 + 20*q^2 + 8*q + 1) + 8) + 18) + 8) + 1) by dsimp [seed4,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q + 1)*(q^2 + 3*q + 1)) (2*(q + 1)*(2*q^2 + 3*q + 2)) ((q + 1)*(q^2 + 3*q + 1)) (4*(q + 1)^2*(q^2 + 3*q + 4)) (2*(q + 1)*(q + 2)*(q^2 + 3*q + 1)) ((q + 1)*(4*q + 1)*(q^2 + 3*q + 1)) t
    · exact seed_minor110 q hq
    · convert_to 0<4*q*(q + 1)^2*(q^4 + 3*q^3 + 8*q^2 + 12*q + 7) using 1 <;> first | exact seed_minor111 q hq | ring
    · convert_to 0≤12*q^2*(q + 1)^5*(q^2 + 4)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor112 q hq | ring
    · ring

theorem seed_ordered_4_7 (q t : ℝ) (hq : 0<q) : ordered t (seed4 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed4 q t) (seed7 q t)=(q*t)^2*(q^4 + 9*q^3 + 19*q^2 + 12*q + t*(8*q^4 + 36*q^3 + 44*q^2 + 12*q + t*(18*q^4 + 48*q^3 + 36*q^2 + 12*q + t*(8*q^4 + 12*q^3 + 8*q^2 + t*(q^4 + 3*q^3 + q^2))))) by dsimp [seed4,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q^3 + 9*q^2 + 19*q + 12)) (2*q*(2*q + 3)*(q^2 + 3*q + 1)) (q^2*(q^2 + 3*q + 1)) (2*q*(8*q^3 + 21*q^2 + 17*q + 6)) (2*q^2*(2*q^2 + 3*q + 2)) (q^2*(q^2 + 3*q + 1)) t
    · exact seed_minor16 q hq
    · convert_to 0<6*q^2*(q + 1)*(7*q^4 + 29*q^3 + 49*q^2 + 44*q + 18) using 1 <;> first | exact seed_minor17 q hq | ring
    · convert_to 0≤108*q^4*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor18 q hq | ring
    · ring
  · rw [show det (seed7 q t) (mulX t (seed4 q t))=(q*t)^2*(q^2 + 3*q + t*(8*q^2 + 12*q + t*(12*q^3 + 36*q^2 + 48*q + t*(12*q^3 + 44*q^2 + 36*q + t*(12*q^3 + 19*q^2 + 9*q + 1) + 8) + 18) + 8) + 1) by dsimp [seed4,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q^2 + 3*q + 1) (2*(2*q^2 + 3*q + 2)) (q^2 + 3*q + 1) (2*(6*q^3 + 17*q^2 + 21*q + 8)) (2*(3*q + 2)*(q^2 + 3*q + 1)) (12*q^3 + 19*q^2 + 9*q + 1) t
    · exact seed_minor13 q hq
    · convert_to 0<6*q*(q + 1)*(2*q^3 + 7*q^2 + 11*q + 7) using 1 <;> first | exact seed_minor14 q hq | ring
    · convert_to 0≤108*q^2*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor15 q hq | ring
    · ring

theorem seed_ordered_5_5 (q t : ℝ) (hq : 0<q) : ordered t (seed5 q t) (seed5 q t) := by
  constructor
  · rw [show det (seed5 q t) (seed5 q t)=0 by dsimp [seed5,mulX,det]; ring]
  · rw [show det (seed5 q t) (mulX t (seed5 q t))=(q*t*(2*q^2*t^2 + 4*q^2*t + 4*q*t^2 + 6*q*t + 2*q + t^2 + 4*t + 1))^2*(1) by dsimp [seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

theorem seed_ordered_5_6 (q t : ℝ) (hq : 0<q) : ordered t (seed5 q t) (seed6 q t) := by
  constructor
  · rw [show det (seed5 q t) (seed6 q t)=(q*t)^2*(4*q^2 + 4*q + t*(12*q^3 + 16*q^2 + 4*q + t*(12*q^4 + 24*q^3 + 16*q^2 + 4*q))) by dsimp [seed5,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (4*q*(q + 1)) (2*q*(q + 1)*(3*q + 1)) (4*q*(q + 1)*(3*q^2 + 3*q + 1)) t
    · exact seed_minor113 q hq
    · convert_to 0≤12*q^2*(q + 1)^4 using 1 <;> first | exact seed_minor39 q hq | ring
    · ring
  · rw [show det (seed6 q t) (mulX t (seed5 q t))=(q*t)^2*(2*q^2 + 3*q + t*(8*q^3 + 20*q^2 + 20*q + t*(8*q^4 + 34*q^3 + 64*q^2 + 56*q + t*(8*q^4 + 40*q^3 + 68*q^2 + 44*q + t*(8*q^4 + 26*q^3 + 26*q^2 + 9*q + 1) + 8) + 18) + 8) + 1) by dsimp [seed5,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q + 1)*(2*q + 1)) (2*(q + 1)*(2*q^2 + 3*q + 2)) ((q + 1)*(2*q^2 + 4*q + 1)) (2*(q + 1)^2*(4*q^2 + 7*q + 8)) (2*(q + 1)*(q + 2)*(2*q^2 + 4*q + 1)) ((q + 1)*(4*q + 1)*(2*q^2 + 4*q + 1)) t
    · exact seed_minor114 q hq
    · convert_to 0<2*q*(q + 1)^2*(2*q^2 + 7*q + 7) using 1 <;> first | exact seed_minor115 q hq | ring
    · convert_to 0≤12*q^2*(q + 1)^5*(2*q^2 + 4*q + 1) using 1 <;> first | exact seed_minor116 q hq | ring
    · ring

theorem seed_ordered_5_7 (q t : ℝ) (hq : 0<q) : ordered t (seed5 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed5 q t) (seed7 q t)=(q*t)^2*(2*q^3 + 9*q^2 + 8*q + t*(16*q^3 + 28*q^2 + 8*q + t*(14*q^4 + 38*q^3 + 26*q^2 + 8*q + t*(8*q^4 + 12*q^3 + 8*q^2 + t*(2*q^4 + 4*q^3 + q^2))))) by dsimp [seed5,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(2*q^2 + 9*q + 8)) (2*q*(4*q^2 + 7*q + 2)) (q^2*(2*q + 1)) (2*q*(7*q^3 + 17*q^2 + 12*q + 4)) (2*q^2*(2*q^2 + 3*q + 2)) (q^2*(2*q^2 + 4*q + 1)) t
    · exact seed_minor117 q hq
    · convert_to 0<2*q^2*(q + 1)*(14*q^4 + 51*q^3 + 70*q^2 + 52*q + 24) using 1 <;> first | exact seed_minor118 q hq | ring
    · convert_to 0≤12*q^4*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) using 1 <;> first | exact seed_minor119 q hq | ring
    · ring
  · rw [show det (seed7 q t) (mulX t (seed5 q t))=(q*t)^2*(2*q + t*(8*q^2 + 12*q + t*(4*q^4 + 22*q^3 + 46*q^2 + 52*q + t*(4*q^4 + 28*q^3 + 64*q^2 + 44*q + t*(4*q^4 + 22*q^3 + 26*q^2 + 10*q + 1) + 8) + 18) + 8) + 1) by dsimp [seed5,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (2*q + 1) (2*(2*q^2 + 3*q + 2)) (2*q^2 + 4*q + 1) (2*(2*q^4 + 11*q^3 + 21*q^2 + 22*q + 8)) (2*(q^4 + 7*q^3 + 16*q^2 + 11*q + 2)) ((2*q + 1)*(2*q^3 + 10*q^2 + 8*q + 1)) t
    · exact seed_minor120 q hq
    · convert_to 0<2*q*(q + 1)*(4*q^3 + 12*q^2 + 17*q + 14) using 1 <;> first | exact seed_minor121 q hq | ring
    · convert_to 0≤12*q^2*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) using 1 <;> first | exact seed_minor122 q hq | ring
    · ring

theorem seed_ordered_6_6 (q t : ℝ) (hq : 0<q) : ordered t (seed6 q t) (seed6 q t) := by
  constructor
  · rw [show det (seed6 q t) (seed6 q t)=0 by dsimp [seed6,mulX,det]; ring]
  · rw [show det (seed6 q t) (mulX t (seed6 q t))=(q*t*(q + 1)*(4*q*t^2 + 2*q*t + t^2 + 4*t + 1))^2*(1) by dsimp [seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

theorem seed_ordered_6_7 (q t : ℝ) (hq : 0<q) : ordered t (seed6 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed6 q t) (seed7 q t)=(q*t)^2*(q^3 + 5*q^2 + 4*q + t*(8*q^3 + 12*q^2 + 4*q + t*(4*q^4 + 10*q^3 + 10*q^2 + 4*q + t*(4*q^4 + 12*q^3 + 8*q^2 + t*(4*q^4 + 5*q^3 + q^2))))) by dsimp [seed6,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)*(q + 4)) (2*q*(q + 1)*(2*q + 1)) (q^2*(q + 1)) (4*q*(q + 1)*(q^2 + q + 1)) (2*q^2*(q + 1)*(q + 2)) (q^2*(q + 1)*(4*q + 1)) t
    · exact seed_minor66 q hq
    · convert_to 0<4*q^2*(q + 1)^2*(q^3 + q^2 + q + 3) using 1 <;> first | exact seed_minor67 q hq | ring
    · convert_to 0≤12*q^4*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor68 q hq | ring
    · ring
  · rw [show det (seed7 q t) (mulX t (seed6 q t))=(q*t)^2*(q + t*(4*q^2 + 12*q + t*(2*q^4 + 14*q^3 + 50*q^2 + 56*q + t*(8*q^4 + 56*q^3 + 92*q^2 + 52*q + t*(14*q^4 + 38*q^3 + 34*q^2 + 11*q + 1) + 8) + 18) + 8) + 1) by dsimp [seed6,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q + 1) (2*(q + 1)*(q + 2)) ((q + 1)*(4*q + 1)) (2*(q + 1)*(q^3 + 6*q^2 + 15*q + 8)) (2*(q + 1)*(2*q^3 + 12*q^2 + 11*q + 2)) ((q + 1)*(14*q^3 + 24*q^2 + 10*q + 1)) t
    · exact seed_minor123 q hq
    · convert_to 0<2*q*(q + 1)^2*(q^2 + 4*q + 7) using 1 <;> first | exact seed_minor124 q hq | ring
    · convert_to 0≤12*q^2*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor125 q hq | ring
    · ring

theorem seed_ordered_7_7 (q t : ℝ) (hq : 0<q) : ordered t (seed7 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed7 q t) (seed7 q t)=0 by dsimp [seed7,mulX,det]; ring]
  · rw [show det (seed7 q t) (mulX t (seed7 q t))=(q*t*(q^2*t^3 + 4*q^2*t^2 + q^2*t + 6*q*t^2 + 6*q*t + t^2 + 4*t + 1))^2*(1) by dsimp [seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

end TypeDEulerian
